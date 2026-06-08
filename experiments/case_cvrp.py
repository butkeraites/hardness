"""Scaled empirical validation of η on recognized CVRP benchmarks (Track 2).

The microgrid study (``case_microgrid.py``) exercises the exact closed form on a compact
instance. This study takes η to *scale* on a recognized benchmark family: robust capacitated
vehicle routing on the VRP-REP Augerat (1995) Set A instances, with interval-uncertain customer
demand. It reuses the sibling ``sirom`` project to turn each benchmark instance into the shared
interval-LP schema (``cvrp.build_request`` → ``lb_A/ub_A/lb_b/ub_b/integer_variables``), generates
a pool of candidate routes by CBC (a protection-level spectrum from nominal to Soyster-robust, plus
random feasible vertices), scores each candidate, and applies the *same* non-redundancy /
validity analysis as the pre-registered H1/H2/H3 (``h1_divergence.py``) — now on real instances.

Demand uncertainty is additive on the right-hand side, so each constraint carries a single
uncertain term and the aggregated closed form (cost ``2^m`` over ``m≈100`` constraints) is
intractable: η is therefore computed by the **sampling** estimator (``compute_hardness_from_
violations``), the scaled-mode counterpart of the exact value. Findings: η is non-redundant with
the worst-case and center/halfwidth indices and tracks the realized Monte-Carlo robustness, on a
benchmark a routing audience recognizes.

Run: python experiments/case_cvrp.py            # full Augerat Set A
Smoke: run(names=[...2 instances...], k=7)       # used by the CI test
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional

import numpy as np
from scipy.stats import bootstrap, kendalltau

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path("/Users/butkeraites/Documents/sirom/demo/vrp/backend")))

from baselines import Problem, score
from baselines.feasibility import feasibility
from experiments.sampler import sample_scenarios, violation_tensor
from hardness_com_sampling import compute_hardness_from_violations
from experiments.h1_divergence import _holm  # reuse the Holm step-down

RESULTS_DIR = Path(__file__).resolve().parent / "results"
SIROM_BACKEND = Path("/Users/butkeraites/Documents/sirom/demo/vrp/backend")

SLUG = "augerat-1995-set-a"
K_NODES = 8            # subsample to depot + k nearest customers (keeps CBC fast; honest, disclosed)
ALPHA_UNC = 0.15       # demand interval half-width: d_j in [q(1-a), q(1+a)]
MODE = "demand"
L_LEVELS = 7           # protection-level CBC solves (nominal -> Soyster)
R_RANDOM = 10          # random-objective feasible vertices
MIN_CANDIDATES = 6
HARD_SCEN, HARD_SEED = 4000, 20260608      # eta sampling estimator
GT_SCEN, GT_SEED = 8000, 4242              # realized-robustness ground truth (independent seed)
TAU_REDUNDANT = 0.95
ALPHA = 0.05
N_BOOT = 5000
TARGETS = ["nvdic", "brittleness", "rrf", "feasibility"]


def _sirom():
    """Import the sirom VRP backend lazily (keeps the module importable without it)."""
    if str(SIROM_BACKEND) not in sys.path:
        sys.path.insert(0, str(SIROM_BACKEND))
    import vrprep
    import cvrp
    return vrprep, cvrp


def cvrp_problem(name: str, k: int = K_NODES, alpha: float = ALPHA_UNC, mode: str = MODE,
                 slug: str = SLUG):
    """Load a VRP-REP benchmark instance, subsample to k customers, and emit the interval-LP."""
    vrprep, cvrp = _sirom()
    inst = vrprep.load_instance(slug, name)
    sub = vrprep.subsample(inst, k)
    # n_scenarios only feeds sirom's own solver options + its cell-budget guard; it does NOT affect
    # the interval-LP arrays we score. Keep it small so larger k (more vars/constraints) is admitted.
    built = cvrp.build_request(sub, mode=mode, alpha=alpha, n_scenarios=5)
    req = built.request
    prob = Problem.from_schema(req)
    return prob, np.array(req["objective"], dtype=float), set(req["integer_variables"]), inst.n


SOLVE_TIME_LIMIT = 15   # s/solve; k<=8 solves finish in ~1s so the detailed result is unaffected;
                        # this only bounds the slower large-k (k=12) solves in the breadth suite.


def _solve(obj: np.ndarray, A: np.ndarray, b: np.ndarray, iset: set, n: int) -> Optional[np.ndarray]:
    import warnings
    import pulp
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        p = pulp.LpProblem("cvrp", pulp.LpMinimize)
        xs = [pulp.LpVariable(f"x{c}", 0, (1 if c in iset else None),
                              "Binary" if c in iset else "Continuous") for c in range(n)]
        p += pulp.lpSum(obj[c] * xs[c] for c in range(n) if obj[c] != 0)
        for r in range(len(b)):
            nz = np.nonzero(A[r])[0]
            if nz.size:
                p += pulp.lpSum(A[r, c] * xs[c] for c in nz) <= b[r]
        p.solve(pulp.PULP_CBC_CMD(msg=0, timeLimit=SOLVE_TIME_LIMIT))
        if pulp.LpStatus[p.status] != "Optimal":   # drop timed-out / infeasible solves (honest)
            return None
        return np.array([v.value() or 0.0 for v in xs])


def candidate_routes(prob: Problem, obj: np.ndarray, iset: set, seed: int,
                     l_levels: int = L_LEVELS, r_random: int = R_RANDOM) -> List[np.ndarray]:
    """Protection-level spectrum (nominal -> Soyster) + random-objective feasible vertices;
    deduplicated, weakly-feasible only — the CVRP analogue of h1's _candidate_solutions."""
    rng = np.random.default_rng(seed)
    A_mid = 0.5 * (prob.lb_A + prob.ub_A)
    b_mid = 0.5 * (prob.lb_b + prob.ub_b)
    raw: List[np.ndarray] = []
    for g in np.linspace(0.0, 1.0, l_levels):
        A_g = (1 - g) * A_mid + g * prob.ub_A
        b_g = (1 - g) * b_mid + g * prob.lb_b
        x = _solve(obj, A_g, b_g, iset, prob.n)
        if x is not None:
            raw.append(x)
    for _ in range(r_random):
        d = rng.normal(size=prob.n)
        x = _solve(d, A_mid, b_mid, iset, prob.n)
        if x is not None:
            raw.append(x)
    seen, kept = set(), []
    for x in raw:
        key = tuple(np.round(x, 6))
        if key in seen:
            continue
        if feasibility(prob, x)["label"] == "infeasible":
            continue
        seen.add(key)
        kept.append(x)
    return kept


def _score_pool(prob: Problem, sols: List[np.ndarray]) -> Dict[str, np.ndarray]:
    """η (sampling) + baselines, sign-aligned so higher == more robust, plus realized
    Monte-Carlo violation rate on an independent ground-truth sample."""
    A, b = sample_scenarios(prob, HARD_SCEN, HARD_SEED)
    Ag, bg = sample_scenarios(prob, GT_SCEN, GT_SEED)
    cols: Dict[str, list] = {k: [] for k in
                             ("eta", "nvdic", "brittleness", "rrf", "feasibility", "vr", "mv")}
    for x in sols:
        g = violation_tensor(prob, x, A, b)
        cols["eta"].append(float(compute_hardness_from_violations(g)["hardness"][0]))
        r = score(prob, x, ["brittleness", "nvdic", "rrf", "feasibility"])
        cols["brittleness"].append(-r["brittleness"]["value"])   # lower beta == more robust
        cols["nvdic"].append(-r["nvdic"]["value"])               # lower NVDIC == more robust
        cols["rrf"].append(r["rrf"]["value"])                    # higher RRF == more robust
        cols["feasibility"].append(r["feasibility"]["value"])
        gg = violation_tensor(prob, x, Ag, bg)
        cols["vr"].append(float((gg > 0.0).any(axis=1).mean()))          # realized shortfall rate
        cols["mv"].append(float(np.maximum(gg, 0.0).sum(axis=1).mean())) # realized mean magnitude
    return {k: np.array(v) for k, v in cols.items()}


def _tau(eta: np.ndarray, base: np.ndarray) -> float:
    if np.ptp(eta) == 0.0 or np.ptp(base) == 0.0:
        return 1.0                                # baseline constant -> can't distinguish (conservative)
    t = kendalltau(eta, base).statistic
    return 1.0 if np.isnan(t) else float(t)


def _summ(arr: List[float]) -> Dict[str, Any]:
    a = np.array(arr)
    if a.size < 2:
        v = float(a[0]) if a.size else float("nan")
        return {"n": int(a.size), "median": v, "ci_lower": v, "ci_upper": v,
                "frac_below_0.95": float(np.mean(a < TAU_REDUNDANT)) if a.size else float("nan"),
                "p_redundant": float("nan")}
    res = bootstrap((a,), np.median, confidence_level=1 - ALPHA, n_resamples=N_BOOT,
                    method="percentile", random_state=np.random.default_rng(0))
    boot = res.bootstrap_distribution
    return {"n": int(a.size), "median": float(np.median(a)),
            "ci_lower": float(res.confidence_interval.low),
            "ci_upper": float(res.confidence_interval.high),
            "frac_below_0.95": float(np.mean(a < TAU_REDUNDANT)),
            "p_redundant": float(np.mean(boot >= TAU_REDUNDANT))}


def export_vendored(name: str, path: Path, k: int = 7, alpha: float = ALPHA_UNC,
                    mode: str = MODE) -> None:
    """Dump one benchmark instance as a self-contained interval-LP (no sirom needed to reload).
    Used to vendor a small instance so the CI test runs without the sibling project / network."""
    prob, obj, iset, full_n = cvrp_problem(name, k, alpha, mode)
    payload = {"name": name, "full_customers": int(full_n), "subsample_k": int(k),
               "mode": mode, "alpha_demand": float(alpha), "objective": obj.tolist(),
               "integer_variables": sorted(int(i) for i in iset),
               "lb_A": prob.lb_A.tolist(), "ub_A": prob.ub_A.tolist(),
               "lb_b": prob.lb_b.tolist(), "ub_b": prob.ub_b.tolist()}
    path.write_text(json.dumps(payload) + "\n")


def load_vendored(path: Path):
    """Reload a vendored instance as a (name, Problem, objective, integer_set, full_n) tuple."""
    d = json.loads(Path(path).read_text())
    prob = Problem(lb_A=np.array(d["lb_A"]), ub_A=np.array(d["ub_A"]),
                   lb_b=np.array(d["lb_b"]), ub_b=np.array(d["ub_b"]))
    return (d["name"], prob, np.array(d["objective"], dtype=float),
            set(d["integer_variables"]), int(d["full_customers"]))


def run(names: Optional[List[str]] = None, k: int = K_NODES, alpha: float = ALPHA_UNC,
        mode: str = MODE, problems: Optional[list] = None, slug: str = SLUG,
        max_instances: Optional[int] = None) -> Dict[str, Any]:
    """Score and analyse a set of CVRP instances. By default builds them from the benchmark via
    sirom; pass ``problems`` as a list of ``(name, Problem, objective, integer_set, full_n)`` to
    bypass sirom (e.g. vendored instances in CI).

    ``mode='demand'`` puts interval uncertainty on the right-hand side (additive); ``'travel_time'``
    puts it on the arc coefficients in the A matrix (multiplying the route variables) — the regime in
    which NVDIC's center/halfwidth depends on the route and can therefore rank candidates.
    ``slug`` selects the VRP-REP family; ``max_instances`` caps how many of its instances are used
    (an even stride over the sorted list — for the large families)."""
    if problems is None:
        vrprep, _ = _sirom()
        if names is None:
            names = sorted(vrprep.list_instances(slug),
                           key=lambda s: (len(s), s))
            if max_instances and len(names) > max_instances:
                step = len(names) / max_instances
                names = [names[int(i * step)] for i in range(max_instances)]
        problems = [(nm,) + cvrp_problem(nm, k, alpha, mode, slug) for nm in names]
    else:
        names = [p[0] for p in problems]
    tau = {t: [] for t in TARGETS}          # tau_b only over instances where the baseline can rank
    nonranking = {t: 0 for t in TARGETS}    # instances where the baseline is constant (can't order)
    eta_vs_rate: List[float] = []           # eta vs realized shortfall rate
    eta_vs_mag: List[float] = []            # eta vs realized mean violation magnitude
    per_instance: List[Dict[str, Any]] = []
    n_dropped = 0

    for idx, (name, prob, obj, iset, full_n) in enumerate(problems):
        sols = candidate_routes(prob, obj, iset, seed=1000 + idx)
        if len(sols) < MIN_CANDIDATES:
            n_dropped += 1
            continue
        sc = _score_pool(prob, sols)
        for t in TARGETS:
            if np.ptp(sc[t]) == 0.0:        # baseline assigns one value to every candidate
                nonranking[t] += 1
            else:
                tau[t].append(_tau(sc["eta"], sc[t]))
        t_rate = kendalltau(sc["eta"], -sc["vr"]).statistic
        t_mag = kendalltau(sc["eta"], -sc["mv"]).statistic
        if not np.isnan(t_rate):
            eta_vs_rate.append(float(t_rate))
        if not np.isnan(t_mag):
            eta_vs_mag.append(float(t_mag))
        per_instance.append({
            "instance": name, "full_customers": int(full_n), "subsampled_to": int(k),
            "vars": int(prob.n), "constraints": int(prob.m), "n_candidates": len(sols),
            "tau_vs_brittleness": round(_tau(sc["eta"], sc["brittleness"]), 4),
            "nvdic_can_rank": bool(np.ptp(sc["nvdic"]) > 0.0),
            "eta_vs_realized_rate_tau": round(float(t_rate), 4) if not np.isnan(t_rate) else None,
            "eta_vs_realized_magnitude_tau": round(float(t_mag), 4) if not np.isnan(t_mag) else None,
        })

    n_scored = len(per_instance)
    summary = {}
    for t in TARGETS:
        s = _summ(tau[t])
        s["nonranking_fraction"] = round(nonranking[t] / n_scored, 4) if n_scored else float("nan")
        s["n_rankable"] = len(tau[t])
        summary[t] = s
    pvals = {t: summary[t]["p_redundant"] for t in TARGETS
             if not np.isnan(summary[t].get("p_redundant", float("nan")))}
    holm = _holm(pvals, ALPHA) if pvals else {}
    decisions = {}
    for t in TARGETS:
        s = summary[t]
        # non-redundant either because it ranks differently (low tau, Holm) OR because it is
        # degenerate (cannot rank the candidates on most instances).
        differs = bool(holm.get(t, False) and s["ci_upper"] < TAU_REDUNDANT)
        degenerate = bool(s["nonranking_fraction"] >= 0.5)
        decisions[t] = {
            "median_tau_b_where_rankable": round(s["median"], 4) if s["n_rankable"] else None,
            "ci_upper": round(s["ci_upper"], 4) if s["n_rankable"] else None,
            "nonranking_fraction": s["nonranking_fraction"],
            "holm_reject_redundancy": bool(holm.get(t, False)),
            "non_redundant": bool(differs or degenerate),
            "reason": "degenerate (cannot rank)" if degenerate else
                      ("orders differently (low tau_b)" if differs else "not established"),
        }
    validity = {"vs_realized_shortfall_rate": _summ(eta_vs_rate),
                "vs_realized_mean_magnitude": _summ(eta_vs_mag)}

    return {
        "config": {"benchmark": slug, "mode": mode, "n_instances": len(names), "n_scored": n_scored,
                   "n_dropped_lt6": n_dropped, "subsample_k": k, "alpha": alpha,
                   "uncertainty": ("interval demand on the RHS (additive)" if mode == "demand"
                                   else "interval travel time in the A matrix (multiplies arcs)")
                                  + "; eta via sampling estimator",
                   "hardness_scenarios": HARD_SCEN, "gt_scenarios": GT_SCEN},
        "summary_kendall_tau_b_vs_eta": summary,
        "decisions_non_redundancy": decisions,
        "validity_eta_vs_realized_robustness": validity,
        "headline_non_redundant_with_brittleness_and_nvdic": bool(
            decisions["brittleness"]["non_redundant"] and decisions["nvdic"]["non_redundant"]),
        "per_instance": per_instance,
        "_raw_tau": {t: tau[t] for t in TARGETS},
    }


def _figure(by_mode: Dict[str, Dict[str, Any]]) -> None:
    """One panel per mode; each shows the per-instance tau_b of every rankable baseline. Baselines
    that are degenerate in a mode (e.g. NVDIC/RRF under demand uncertainty) get no box and are
    annotated as non-ranking — the visual contrast between the two regimes."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    modes = list(by_mode)
    fig, axes = plt.subplots(1, len(modes), figsize=(6.4 * len(modes), 4.2), sharey=True)
    if len(modes) == 1:
        axes = [axes]
    titles = {"demand": "Demand uncertainty (RHS)", "travel_time": "Travel-time uncertainty (A)"}
    for ax, mode in zip(axes, modes):
        res = by_mode[mode]
        raw = res["_raw_tau"]
        rankable = [k for k in raw if raw[k]]
        degenerate = [k for k in raw if not raw[k]]
        if rankable:
            ax.boxplot([raw[k] for k in rankable], tick_labels=rankable, showmeans=True)
        ax.axhline(TAU_REDUNDANT, ls="--", color="crimson",
                   label=f"redundancy threshold {TAU_REDUNDANT}")
        if degenerate:
            ax.text(0.5, -0.18, "non-ranking (degenerate): " + ", ".join(degenerate),
                    transform=ax.transAxes, ha="center", fontsize=8, color="gray")
        ax.set_title(titles.get(mode, mode))
        ax.legend(loc="lower left", fontsize=8)
    axes[0].set_ylabel("Kendall $\\tau_b$ vs sampling $\\eta$ (per instance)")
    fig.suptitle("Augerat CVRP: rank divergence of $\\eta$ from each baseline, by uncertainty regime")
    fig.tight_layout()
    out = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "img" / "cvrp_tau_distribution.png"
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=130, bbox_inches="tight")
    plt.close(fig)
    print(f"  figure -> {out}")


# ----------------------- breadth suite over families x k -----------------------

SUITE = [
    # (slug, k, max_instances) — bounded so the whole suite finishes in ~1 h on a few cores.
    # Breadth across SEVEN benchmark families at k=8:
    ("augerat-1995-set-a", 8, 12),
    ("augerat-1995-set-b", 8, 12),
    ("augerat-1995-set-p", 8, 12),
    ("christofides-et-al-1979-cmt", 8, 12),
    ("uchoa-et-al-2014", 8, 10),
    ("golden-et-al-1998-set-1", 8, 10),
    ("li-et-al-2005", 8, 10),
    # Larger subsample (k=12) probe on two families (k=12 CBC is ~100x slower):
    ("augerat-1995-set-a", 12, 5),
    ("augerat-1995-set-b", 12, 5),
]


def _compact(res: Dict[str, Any]) -> Dict[str, Any]:
    """A small per-(family, k, mode) summary — medians/CIs/non-ranking only (no raw per-instance
    arrays), so a fan-out worker returns little context."""
    s = res["summary_kendall_tau_b_vs_eta"]

    def b(t: str) -> Dict[str, Any]:
        x = s[t]
        ok = x["n_rankable"] > 0
        return {"median": round(x["median"], 4) if ok else None,
                "ci_lower": round(x["ci_lower"], 4) if ok else None,
                "ci_upper": round(x["ci_upper"], 4) if ok else None,
                "n_rankable": x["n_rankable"], "nonranking_fraction": x["nonranking_fraction"]}

    v = res["validity_eta_vs_realized_robustness"]
    return {"n_scored": res["config"]["n_scored"],
            "brittleness": b("brittleness"), "nvdic": b("nvdic"),
            "rrf": b("rrf"), "feasibility": b("feasibility"),
            "validity_rate": {q: round(v["vs_realized_shortfall_rate"][q], 4)
                              for q in ("median", "ci_lower", "ci_upper")},
            "validity_magnitude": {q: round(v["vs_realized_mean_magnitude"][q], 4)
                                   for q in ("median", "ci_lower", "ci_upper")}}


def run_family_k(slug: str, k: int, max_instances: Optional[int] = None,
                 alpha: float = ALPHA_UNC) -> Dict[str, Any]:
    """Run both uncertainty regimes for one (family, k) and return the compact summary."""
    out = {"slug": slug, "k": k, "max_instances": max_instances, "alpha": alpha, "modes": {}}
    for mode in ("demand", "travel_time"):
        out["modes"][mode] = _compact(run(slug=slug, k=k, mode=mode,
                                           max_instances=max_instances, alpha=alpha))
    return out


def _run_worker_subprocess(job):
    """Run one (family,k) job as a fresh CLI subprocess (avoids the spawn-import pitfalls of a
    process pool; each subprocess is exactly the reproducible ``--family`` command)."""
    import os
    import subprocess
    slug, k, mx = job
    script = str(Path(__file__).resolve())
    cmd = [sys.executable, script, "--family", slug, "--k", str(k)]
    if mx:
        cmd += ["--max", str(mx)]
    proc = subprocess.run(cmd, capture_output=True, text=True,
                          cwd=str(Path(script).resolve().parents[1]),
                          env={**os.environ, "PYTHONWARNINGS": "ignore"})
    try:
        return json.loads(proc.stdout)
    except Exception:
        return {"slug": slug, "k": k, "max_instances": mx,
                "error": (proc.stderr or proc.stdout)[-400:]}


def run_suite(suite=SUITE, parallel: bool = True) -> Dict[str, Any]:
    """Run the whole breadth suite (the reproducible aggregate). Each (family,k) job is an
    independent, deterministic CLI subprocess, so they fan out across cores."""
    if parallel and len(suite) > 1:
        import os
        from concurrent.futures import ThreadPoolExecutor
        workers = max(1, (os.cpu_count() or 2) - 1)
        with ThreadPoolExecutor(max_workers=workers) as ex:
            rows = list(ex.map(_run_worker_subprocess, suite))
    else:
        rows = [_run_worker_subprocess(j) for j in suite]
    return {"config": {"alpha": ALPHA_UNC, "hardness_scenarios": HARD_SCEN,
                       "gt_scenarios": GT_SCEN, "n_jobs": len(suite),
                       "solve_time_limit_s": SOLVE_TIME_LIMIT,
                       "metric_note": ("each baseline's {median, ci_*} is the median Kendall tau_b "
                                       "between eta's ranking and that baseline's ranking (lower = "
                                       "more divergent); nonranking_fraction is the share of instances "
                                       "where the baseline assigns one value to all routes (cannot "
                                       "rank). validity_* is eta vs realized robustness (Kendall tau_b)."),
                       "thin_pool_min_n": 4},
            "suite": rows}


_FAMILY_LABEL = {
    "augerat-1995-set-a": "Augerat-A", "augerat-1995-set-b": "Augerat-B",
    "augerat-1995-set-p": "Augerat-P", "christofides-et-al-1979-cmt": "Christofides",
    "uchoa-et-al-2014": "Uchoa-2014", "golden-et-al-1998-set-1": "Golden",
    "li-et-al-2005": "Li-2005",
}


def breadth_table_rows(suite_json: Dict[str, Any]) -> List[Dict[str, Any]]:
    """Flatten the suite into one row per (family,k): the headline numbers for the paper table."""
    rows = []
    for r in suite_json["suite"]:
        if "error" in r:
            rows.append({"family": _FAMILY_LABEL.get(r["slug"], r["slug"]), "k": r["k"],
                         "error": True})
            continue
        dm, tt = r["modes"]["demand"], r["modes"]["travel_time"]
        rows.append({
            "family": _FAMILY_LABEL.get(r["slug"], r["slug"]), "k": r["k"],
            "dem_n": dm["n_scored"], "dem_brit": dm["brittleness"]["median"],
            "dem_nvdic_nonrank": dm["nvdic"]["nonranking_fraction"],
            "tt_n": tt["n_scored"], "tt_brit": tt["brittleness"]["median"],
            "tt_nvdic": tt["nvdic"]["median"], "tt_nvdic_nonrank": tt["nvdic"]["nonranking_fraction"],
            "dem_valid": dm["validity_magnitude"]["median"],
            "tt_valid": tt["validity_magnitude"]["median"],
        })
    return rows


def _print_breadth(suite_json: Dict[str, Any]) -> None:
    rows = breadth_table_rows(suite_json)
    print(f"\n  breadth suite ({len(rows)} family-k jobs):")
    print(f"  {'family':<13}{'k':>3} | {'DEMAND: n':>10}{'brit':>7}{'nvdic-nr':>9} | "
          f"{'TRAVEL: n':>10}{'brit':>7}{'nvdic':>7}{'nvdic-nr':>9} | {'valid(d/t)':>12}")
    for r in rows:
        if r.get("error"):
            print(f"  {r['family']:<13}{r['k']:>3} | (error)"); continue
        def f(v): return "  n/a" if v is None else f"{v:5.2f}"
        print(f"  {r['family']:<13}{r['k']:>3} | {r['dem_n']:>10}{f(r['dem_brit']):>7}"
              f"{100*r['dem_nvdic_nonrank']:>8.0f}% | {r['tt_n']:>10}{f(r['tt_brit']):>7}"
              f"{f(r['tt_nvdic']):>7}{100*r['tt_nvdic_nonrank']:>8.0f}% | "
              f"{f(r['dem_valid'])}/{f(r['tt_valid'])}")


def breadth_figure(suite_json: Dict[str, Any], out: Optional[Path] = None) -> None:
    """Per-family median tau_b of eta vs brittleness (both regimes) and vs NVDIC (travel-time, where it
    can rank), at k=8 — the visual that the non-redundancy holds across the whole benchmark suite."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    rows = [r for r in breadth_table_rows(suite_json) if r.get("k") == 8 and not r.get("error")]
    THIN = 4  # travel bars suppressed below this pool size (honest: thin pools shown as no bar)

    def tt(r, key):
        return r[key] if (r.get("tt_n", 0) >= THIN and r.get(key) is not None) else 0.0
    fams = [r["family"] for r in rows]
    x = np.arange(len(fams))
    w = 0.27
    fig, ax = plt.subplots(figsize=(9.5, 4.2))
    ax.bar(x - w, [r["dem_brit"] for r in rows], w, label="demand: $\\eta$ vs brittleness", color="#1f77b4")
    ax.bar(x, [tt(r, "tt_brit") for r in rows], w, label="travel: $\\eta$ vs brittleness", color="#2ca02c")
    ax.bar(x + w, [tt(r, "tt_nvdic") for r in rows], w, label="travel: $\\eta$ vs NVDIC", color="#d62728")
    ax.axhline(TAU_REDUNDANT, ls="--", color="crimson", lw=1, label=f"redundancy threshold {TAU_REDUNDANT}")
    thin = [r["family"] for r in rows if r.get("tt_n", 0) < THIN]
    if thin:
        ax.text(0.5, -0.30, "travel-time pool too thin to plot ($n<4$): " + ", ".join(thin),
                transform=ax.transAxes, ha="center", fontsize=8, color="gray")
    ax.set_xticks(x); ax.set_xticklabels(fams, rotation=20, ha="right", fontsize=9)
    ax.set_ylabel("median Kendall $\\tau_b$ vs $\\eta$")
    ax.set_ylim(0, 1.0)
    ax.set_title("Non-redundancy of $\\eta$ across seven CVRP benchmark families ($k=8$)\n"
                 "(NVDIC/RRF are degenerate under demand uncertainty, so no demand bar; "
                 "lower $\\tau_b$ = more divergent)")
    ax.legend(loc="upper right", fontsize=8, ncol=2)
    fig.tight_layout()
    out = out or (Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "img" / "cvrp_breadth.png")
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=130, bbox_inches="tight")
    plt.close(fig)
    print(f"  breadth figure -> {out}")


def _print_mode(res: Dict[str, Any]) -> None:
    cfg = res["config"]
    print(f"\n[{cfg['mode']}] {cfg['uncertainty'].split(';')[0]} "
          f"({cfg['n_scored']}/{cfg['n_instances']} instances, k={cfg['subsample_k']}, "
          f"alpha={cfg['alpha']}):")
    for t, s in res["summary_kendall_tau_b_vs_eta"].items():
        d = res["decisions_non_redundancy"][t]
        med = "n/a" if not s["n_rankable"] else f"{s['median']:.3f}"
        print(f"  η vs {t:<12} median τ_b={med} (rankable {s['n_rankable']}/{cfg['n_scored']}, "
              f"non-ranking {100*s['nonranking_fraction']:.0f}%)  "
              f"non-redundant={d['non_redundant']} [{d['reason']}]")
    v = res["validity_eta_vs_realized_robustness"]
    vr, vm = v["vs_realized_shortfall_rate"], v["vs_realized_mean_magnitude"]
    print(f"  η vs realized RATE: τ_b={vr['median']:.3f} CI[{vr['ci_lower']:.3f},{vr['ci_upper']:.3f}]"
          f"   η vs realized MAGNITUDE: τ_b={vm['median']:.3f} "
          f"CI[{vm['ci_lower']:.3f},{vm['ci_upper']:.3f}]")


def _main_detailed() -> int:
    """Default: the detailed Augerat Set-A k=8 study (both regimes) -> case_cvrp.json + figure."""
    import time
    t0 = time.time()
    by_mode = {mode: run(mode=mode) for mode in ("demand", "travel_time")}
    RESULTS_DIR.mkdir(exist_ok=True)
    (RESULTS_DIR / "case_cvrp.json").write_text(json.dumps(by_mode, indent=2) + "\n")
    print(f"CVRP scaled validation on {SLUG} — two uncertainty regimes")
    for mode in by_mode:
        _print_mode(by_mode[mode])
    _figure(by_mode)
    print(f"\n  results -> {RESULTS_DIR / 'case_cvrp.json'}  ({time.time()-t0:.0f}s)")
    return 0


def _main() -> int:
    import argparse
    ap = argparse.ArgumentParser(description="CVRP scaled validation of hardness")
    ap.add_argument("--family", help="VRP-REP slug to run one (family,k) slice for (fan-out worker)")
    ap.add_argument("--k", type=int, default=K_NODES)
    ap.add_argument("--max", type=int, default=None, help="cap instances (large families)")
    ap.add_argument("--suite", action="store_true", help="run the whole breadth suite (parallel)")
    ap.add_argument("--breadth-figure", metavar="JSON",
                    help="regenerate the breadth figure + table from an existing suite JSON")
    args = ap.parse_args()

    if args.family:                      # worker: print ONLY compact JSON for one (family, k)
        print(json.dumps(run_family_k(args.family, args.k, args.max)))
        return 0
    if args.breadth_figure:
        res = json.loads(Path(args.breadth_figure).read_text())
        _print_breadth(res)
        breadth_figure(res)
        return 0
    if args.suite:                       # reproducible breadth aggregate
        import time
        t0 = time.time()
        res = run_suite()
        RESULTS_DIR.mkdir(exist_ok=True)
        (RESULTS_DIR / "case_cvrp_suite.json").write_text(json.dumps(res, indent=2) + "\n")
        print(f"breadth suite: {len(res['suite'])} (family,k) jobs in {time.time()-t0:.0f}s "
              f"-> {RESULTS_DIR / 'case_cvrp_suite.json'}")
        _print_breadth(res)
        breadth_figure(res)
        return 0
    return _main_detailed()


if __name__ == "__main__":
    raise SystemExit(_main())
