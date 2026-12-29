"""Microgrid sizing on public data: does hardness beat brittleness at 48 real sites?

Replaces the hand-tuned instance of ``case_microgrid.py`` as the paper's evidence (that
instance was searched until eta agreed with the realized ranking; it stays only as a worked
illustration). Every rule below was written down before any score was computed:

- sites: the 48 contiguous US state capitals (``microgrid_data.py``, NASA POWER);
- two adequacy periods: Jun-Aug 14-17h and Dec-Feb 17-20h, local solar time;
- interval of each capacity factor = [P10, P90] of 2018-2020; demand 10 MW and firm supply
  3 MW in both periods; cost per MW: solar 1.0, wind 1.5 (IRENA 2024 installed costs);
- budget = 1.25 x the cheapest plan feasible at the interval midpoints; 21 plans on the
  iso-cost line, solar share 0..100 %; pool = plans at least weakly feasible (site dropped
  and counted when fewer than 5);
- judge: the real hours of 2021-2023, not the uniform model. Shortfall S = S1 + S2;
  rate = 1 - (1-p1)(1-p2);
- decision, per judge and per metric: 95 % bootstrap CI (9 Census divisions as clusters,
  5000 replicates, seed 0) of the mean difference eta_weighted - brittleness, oriented so
  that positive = eta better. "better" / "worse" if the CI excludes 0, else "no difference".

Two more panels: 1000 random instances judged by the exact uniform model, and 1000
neighbours of the old instance (every parameter x U(0.8, 1.2)), which ask how special the
searched numbers were.

Run: python experiments/case_microgrid_sites.py      (~2 min, no network, no solver)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import REGISTRY, Problem, score
from baselines.tolerance import SOLVER_TOL, top_set
from experiments._stats import tau_b
from experiments.microgrid_data import SITES, WINDOWS, load
from hardness_fechado import LPIntervalConstraint, OPUUHardness

OUT = Path(__file__).resolve().parent / "results" / "case_microgrid_sites.json"
FIT_YEARS, TEST_YEARS = (2018, 2019, 2020), (2021, 2022, 2023)
DEMAND, FIRM, N_PLANS, MIN_POOL = 10.0, 3.0, 21, 5
BASE = dict(quantiles=(0.10, 0.90), slack=1.25, wind_cost=1.5)
SENSITIVITY = {
    "P5-P95": dict(quantiles=(0.05, 0.95)), "P25-P75": dict(quantiles=(0.25, 0.75)),
    "slack 1.0": dict(slack=1.0), "slack 1.5": dict(slack=1.5), "slack 2.0": dict(slack=2.0),
    "wind cost 1.1": dict(wind_cost=1.1),
}
N_RANDOM, RANDOM_SEED = 1000, 20261228
N_NEIGHBOURS, NEIGHBOUR_SEED = 1000, 20261229
N_BOOT, BOOT_SEED = 5000, 0
PRIMARY = ("hardness_weighted", "brittleness")
MEASURES = PRIMARY + ("hardness_aggregated", "chance", "rrf", "gamma", "feasibility", "nvdic",
                      "mean_shortfall_model")     # the last: exact E[S] under the uniform model
METRICS = ("tau_rate", "tau_shortfall", "pick_rate", "pick_shortfall")
Judge = Callable[[np.ndarray], Tuple[float, float]]


def make_problem(cf: np.ndarray, demand: np.ndarray, firm: float) -> Problem:
    """cf[j, i] = (lo, hi) capacity factor of source i in period j; rows D - firm - cf.x <= 0."""
    b = -(np.asarray(demand, dtype=float) - firm)
    return Problem(lb_A=-cf[:, :, 1], ub_A=-cf[:, :, 0], lb_b=b, ub_b=b)


def cheapest_nominal(cf: np.ndarray, need: np.ndarray, cost: np.ndarray) -> float:
    """min cost.x s.t. mid(cf) x >= need, x >= 0 (two variables: enumerate the vertices)."""
    mid = cf.mean(axis=2)
    cand = [np.linalg.solve(mid, need)] if abs(np.linalg.det(mid)) > 1e-12 else []
    for i in range(2):
        if (mid[:, i] > 0).all():
            x = np.zeros(2)
            x[i] = (need / mid[:, i]).max()
            cand.append(x)
    ok = [cost @ x for x in cand if (x >= 0).all() and (mid @ x >= need - 1e-9).all()]
    return float(min(ok)) if ok else float("nan")


def isocost(budget: float, cost: np.ndarray, n: int) -> List[np.ndarray]:
    return [np.array([s * budget / cost[0], (1 - s) * budget / cost[1]])
            for s in np.linspace(0.0, 1.0, n)]


def exact_model(prob: Problem, x: np.ndarray) -> Tuple[float, float]:
    """(P(any shortfall), E[S]) under independent uniforms, closed form."""
    active = np.flatnonzero(prob.violation_bounds(x)[1] > 0)
    if active.size == 0:
        return 0.0, 0.0
    calc = OPUUHardness([LPIntervalConstraint(prob.lb_A[j], prob.ub_A[j], prob.lb_b[j], prob.ub_b[j])
                         for j in active], weights=np.full(active.size, 1.0 / active.size))
    r = calc.hardness(x, mode="weighted")
    return (float(1.0 - np.prod(1.0 - np.asarray(r["p_violation_per_constraint"]))),
            float(np.sum(r["expected_violation_per_constraint"])))


def real_judge(hours: List[np.ndarray], need: np.ndarray) -> Judge:
    def judge(x: np.ndarray) -> Tuple[float, float]:
        g = [d - h @ x for h, d in zip(hours, need)]
        g = [np.where(v <= SOLVER_TOL * max(1.0, d), 0.0, v) for v, d in zip(g, need)]
        p = np.array([(v > 0).mean() for v in g])
        return float(1.0 - np.prod(1.0 - p)), float(sum(v.mean() for v in g))
    return judge


def evaluate(prob: Problem, plans: List[np.ndarray], judge: Optional[Judge],
             min_pool: int = MIN_POOL) -> Optional[Dict[str, Any]]:
    """Per-measure metrics on one pool; None when fewer than ``min_pool`` plans qualify."""
    pool = [x for x in plans if (prob.violation_bounds(x)[0] <= 0).all()]
    if len(pool) < min_pool:
        return None
    names = [m for m in MEASURES if m in REGISTRY]
    model = np.array([exact_model(prob, x) for x in pool])
    truth = model if judge is None else np.array([judge(x) for x in pool])
    s: Dict[str, List[float]] = {m: [] for m in names}
    for x in pool:
        r = score(prob, x, names)
        for m in names:
            v = float(r[m]["value"])
            s[m].append(v if REGISTRY[m].higher_is_better else -v)
    s["mean_shortfall_model"] = list(-model[:, 1])
    out: Dict[str, Any] = dict(n_plans=len(pool),
                               strongly_feasible=bool(any((prob.violation_bounds(x)[1] <= 0).all()
                                                          for x in pool)),
                               best_shortfall=float(truth[:, 1].min()),
                               best_rate=float(truth[:, 0].min()))
    for m, v in s.items():
        top = sorted(top_set(v))              # tied picks: average over the tied set
        out[m] = dict(tau_rate=tau_b(v, -truth[:, 0]), tau_shortfall=tau_b(v, -truth[:, 1]),
                      pick_rate=float(truth[top, 0].mean()),
                      pick_shortfall=float(truth[top, 1].mean()), n_tied=len(top))
    return out


def compare(rows: List[Dict[str, Any]], clusters: List[Any], a: str = PRIMARY[0],
            b: str = PRIMARY[1]) -> Dict[str, Any]:
    """Mean paired difference a - b per metric (positive = a better) with cluster CI."""
    clusters = np.asarray(clusters)
    out = {}
    for metric in METRICS:
        sign = 1.0 if metric.startswith("tau") else -1.0
        ok = [i for i, r in enumerate(rows)
              if r[a][metric] is not None and r[b][metric] is not None]
        if not ok:
            out[metric] = dict(n=0, verdict="not comparable")
            continue
        d = np.array([sign * (rows[i][a][metric] - rows[i][b][metric]) for i in ok])
        _, code = np.unique(clusters[ok], return_inverse=True)
        tot, cnt = np.bincount(code, weights=d), np.bincount(code)
        pick = np.random.default_rng(BOOT_SEED).integers(0, tot.size, size=(N_BOOT, tot.size))
        lo, hi = np.quantile(tot[pick].sum(axis=1) / cnt[pick].sum(axis=1), [0.025, 0.975])
        tie = np.abs(d) <= SOLVER_TOL
        out[metric] = dict(
            n=len(ok), mean_a=float(np.mean([rows[i][a][metric] for i in ok])),
            mean_b=float(np.mean([rows[i][b][metric] for i in ok])),
            diff=float(d.mean()), ci=[float(lo), float(hi)],
            wins=int((~tie & (d > 0)).sum()), ties=int(tie.sum()), losses=int((~tie & (d < 0)).sum()),
            verdict="better" if lo > 0 else "worse" if hi < 0 else "no difference")
    return out


def summarize(rows: List[Dict[str, Any]], clusters: List[Any], n_total: int) -> Dict[str, Any]:
    def med(m: str, k: str) -> Optional[float]:
        v = [r[m][k] for r in rows if r[m][k] is not None]
        return float(np.median(v)) if v else None
    return dict(
        n_instances=n_total, n_used=len(rows),
        n_with_strongly_feasible=int(sum(r["strongly_feasible"] for r in rows)),
        eta_vs_brittleness=compare(rows, clusters),
        # exploratory (not in the pre-registered rule): the two strongest alternatives
        eta_vs_model_mean=compare(rows, clusters, b="mean_shortfall_model"),
        eta_vs_chance=compare(rows, clusters, b="chance"),
        best_possible=dict(shortfall=float(np.mean([r["best_shortfall"] for r in rows])),
                           rate=float(np.mean([r["best_rate"] for r in rows]))),
        per_measure={m: dict(
            {f"median_{k}": med(m, k) for k in METRICS[:2]},
            **{f"mean_{k}": float(np.mean([r[m][k] for r in rows])) for k in METRICS[2:]},
            n_cannot_rank=int(sum(r[m]["n_tied"] == r["n_plans"] for r in rows)))
            for m in MEASURES})


def site_panel(data, quantiles, slack, wind_cost) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    cost, need = np.array([1.0, wind_cost]), np.full(2, DEMAND - FIRM)
    rows, div, per_site = [], [], {}
    for st, win in data.items():
        fit = [cf[np.isin(y, FIT_YEARS)] for y, cf in win.values()]
        test = [cf[np.isin(y, TEST_YEARS)] for y, cf in win.values()]
        cf = np.array([np.quantile(h, quantiles, axis=0).T for h in fit])
        prob = make_problem(cf, np.full(2, DEMAND), FIRM)
        base = cheapest_nominal(cf, need, cost)
        r = None
        if np.isfinite(base):
            r = evaluate(prob, isocost(slack * base, cost, N_PLANS), real_judge(test, need))
        per_site[st] = dict(division=SITES[st][3], cf=np.round(cf, 4).tolist(),
                            budget=slack * base if np.isfinite(base) else None, result=r)
        if r is not None:
            rows.append(r)
            div.append(SITES[st][3])
    return summarize(rows, div, len(data)), per_site


def random_panel() -> Dict[str, Any]:
    rng = np.random.default_rng(RANDOM_SEED)
    rows = []
    for _ in range(N_RANDOM):
        lo = rng.uniform(0.0, 0.4, size=(2, 2))
        cf = np.stack([lo, lo + rng.uniform(0.05, 0.5, size=(2, 2))], axis=2)
        demand = rng.uniform(8.0, 16.0, size=2)
        cost = np.array([1.0, rng.uniform(1.0, 1.6)])
        budget = rng.uniform(1.0, 2.0) * cheapest_nominal(cf, demand - 4.0, cost)
        r = evaluate(make_problem(cf, demand, 4.0), isocost(budget, cost, N_PLANS), None)
        if r is not None:
            rows.append(r)
    return summarize(rows, list(range(len(rows))), N_RANDOM)


OLD = dict(cf=np.array([[[0.10, 0.35], [0.10, 0.40]], [[0.00, 0.08], [0.25, 0.60]]]),
           demand=np.array([14.0, 12.0]), firm=4.0, wind_cost=1.1, budget=44.5)


def _old_pattern(cf, demand, firm, wind_cost, budget) -> Optional[Tuple[bool, bool]]:
    r = evaluate(make_problem(cf, demand, firm),
                 isocost(budget, np.array([1.0, wind_cost]), 7), None, min_pool=2)
    if r is None:
        return None
    return tuple(r[m]["pick_shortfall"] <= r["best_shortfall"] + SOLVER_TOL for m in PRIMARY)


def neighbour_panel() -> Dict[str, Any]:
    rng = np.random.default_rng(NEIGHBOUR_SEED)
    hits = []
    for _ in range(N_NEIGHBOURS):
        def u(a):
            return np.asarray(a) * rng.uniform(0.8, 1.2, size=np.shape(a))
        h = _old_pattern(np.sort(u(OLD["cf"]), axis=2), u(OLD["demand"]), float(u(OLD["firm"])),
                         float(u(OLD["wind_cost"])), float(u(OLD["budget"])))
        if h is not None:
            hits.append(h)
    n = len(hits)
    count = {k: sum(h == v for h in hits) for k, v in
             dict(eta_right_brittleness_wrong=(True, False), both_right=(True, True),
                  both_wrong=(False, False), eta_wrong_brittleness_right=(False, True)).items()}
    return dict(original=dict(zip(("eta_right", "brittleness_right"), _old_pattern(**OLD))),
                n_drawn=N_NEIGHBOURS, n_used=n, counts=count,
                fractions={k: v / n for k, v in count.items()})


def run() -> Dict[str, Any]:
    data = load()
    primary, per_site = site_panel(data, **BASE)
    return dict(
        config=dict(fit_years=FIT_YEARS, test_years=TEST_YEARS, demand_mw=DEMAND, firm_mw=FIRM,
                    n_plans=N_PLANS, min_pool=MIN_POOL, windows=WINDOWS, tol=SOLVER_TOL,
                    random_seed=RANDOM_SEED, neighbour_seed=NEIGHBOUR_SEED, **BASE),
        sites=primary,
        sensitivity={k: site_panel(data, **{**BASE, **v})[0] for k, v in SENSITIVITY.items()},
        random=random_panel(), old_instance_neighbours=neighbour_panel(), per_site=per_site)


def _print(name: str, s: Dict[str, Any]) -> None:
    print(f"\n{name}: {s['n_used']}/{s['n_instances']} used, "
          f"{s['n_with_strongly_feasible']} with a strongly feasible plan")
    for k, c in s["eta_vs_brittleness"].items():
        if c["n"]:
            print(f"  {k:<15} n={c['n']:<4} eta {c['mean_a']:7.3f}  brit {c['mean_b']:7.3f}  "
                  f"diff {c['diff']:+.4f} [{c['ci'][0]:+.4f}, {c['ci'][1]:+.4f}] "
                  f"W/T/L {c['wins']}/{c['ties']}/{c['losses']} -> {c['verdict']}")


if __name__ == "__main__":
    res = run()
    OUT.write_text(json.dumps(res, indent=1, allow_nan=False) + "\n")
    _print("sites (primary)", res["sites"])
    for k, v in res["sensitivity"].items():
        _print(k, v)
    _print("random", res["random"])
    print(json.dumps(res["sites"]["per_measure"], indent=1))
    print("model mean:", json.dumps(res["sites"]["eta_vs_model_mean"]))
    print("chance:", json.dumps({k: v["eta_vs_chance"] for k, v in
                                 dict(sites=res["sites"], random=res["random"],
                                      **res["sensitivity"]).items()}))
    print("old instance:", json.dumps(res["old_instance_neighbours"]))
