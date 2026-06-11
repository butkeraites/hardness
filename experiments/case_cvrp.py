"""Scaled empirical validation of η on recognized CVRP benchmarks (Track 2).

The microgrid study (``case_microgrid.py``) exercises the exact closed form on a compact
instance. This study takes η to *scale* on a recognized benchmark family: robust capacitated
vehicle routing on the VRP-REP Augerat (1995) Set A instances, with interval-uncertain customer
demand. It reuses the sibling ``sirom`` project to turn each benchmark instance into the shared
interval-LP schema (``cvrp.build_request`` → ``lb_A/ub_A/lb_b/ub_b/integer_variables``), generates
a pool of candidate routes by CBC (a protection-level spectrum from nominal to Soyster-robust, plus
random feasible vertices), scores each candidate, and applies the *same* non-redundancy /
validity analysis as the committed analysis plan's H1/H2/H3 (``h1_divergence.py``) — now on
real instances.

Demand uncertainty is additive on the right-hand side, so each constraint carries a
single uncertain term (K_j = 1) and the EXACT aggregated hardness is linear in m via the
mean-violation identity (eta_agg = 1 - sum_j E[Z_j+] / sum_j beta_j; Lemma 1 + linearity
of expectation — see proofs/07-aggregated.md and 09-complexity.md). The submitted
manuscript justified the sampling estimator with a "2^m intractable" claim that its own
Lemma 1 refutes (referee Major 4 / Q4); this revision computes ``eta_exact`` on every
pool, re-runs every analysis on the exact value, and keeps the sampling estimator as a
cross-checked column so the paper can report whether the sampled conclusions survive.

R1 pool hygiene (referee Major 7): pools enlarged (protection spectrum 13 levels +
30 perturbed/random objectives, minimum pool 8) and every tau summary is also reported
stratified by pool size — no median is quoted over 4-item pools again. The breadth
suite gains a full-instance tier (no subsampling) now that exact eta is O(m): the
binding cost there is CBC candidate generation, time-boxed and reported honestly.

R4 (Claim 13): the full-instance tier's MILP candidate generation exceeded any laptop
budget, so that tier is now scored on a HEURISTIC route pool — Clarke-Wright savings +
polar sweep + randomized perturbations, no MILP anywhere, replicated across the k-tier's
protection-level spectrum (routes at effective capacity Q/(1+g*alpha), schedules at the
g-protected rate — what a CBC solve of the g-protected data satisfies)
(``run_full_tier_heuristic``; seed ``FULL_POOL_SEED``). The point of the tier is scoring
meaningful candidates at full scale, not optimal routing; the honest MILP-budget note is
kept in the artifact.

Run: python experiments/case_cvrp.py                  # full Augerat Set A
     python experiments/case_cvrp.py --full-heuristic # only the full tier, in-place update
Smoke: run(names=[...2 instances...], k=7)             # used by the CI test
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional

import numpy as np
from scipy.stats import bootstrap, kendalltau

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from baselines import Problem, score
from baselines.feasibility import feasibility
from experiments._stats import holm as _holm  # centralized Holm step-down (R1)
from experiments.sampler import sample_scenarios, violation_tensor
from hardness_com_sampling import compute_hardness_from_violations

RESULTS_DIR = Path(__file__).resolve().parent / "results"
# Sibling-project provenance (referee Minor 7): the path is configuration, not a
# hardcoded absolute; the name/commit land in every result JSON's config block.
SIROM_BACKEND = Path(os.environ.get(
    "SIROM_BACKEND", str(Path.home() / "Documents" / "sirom" / "demo" / "vrp" / "backend")))

SLUG = "augerat-1995-set-a"
K_NODES = 8            # subsample to depot + k nearest customers (honest, disclosed)
ALPHA_UNC = 0.15       # demand interval half-width: d_j in [q(1-a), q(1+a)]
MODE = "demand"
L_LEVELS = 13          # protection-level CBC solves (nominal -> Soyster); R1: 7 -> 13
R_RANDOM = 30          # perturbed-cost + random-objective vertices; R1: 10 -> 30
MIN_CANDIDATES = 8     # R1: 6 -> 8 (no tau medians over 4-6-item pools)
POOL_STRATA = ((8, 11), (12, 15), (16, 10**9))   # pool-size-stratified reporting (Major 7)
HARD_SCEN, HARD_SEED = 4000, 20260608      # eta sampling estimator
GT_SCEN, GT_SEED = 8000, 4242              # realized-robustness ground truth (independent seed)
TAU_REDUNDANT = 0.95
ALPHA = 0.05
N_BOOT = 5000
TARGETS = ["nvdic", "brittleness", "rrf", "feasibility"]


def sirom_provenance() -> Dict[str, Any]:
    """Name + path + commit of the sibling project that builds the interval-LPs
    (cited in the paper; referee Minor 7)."""
    commit = None
    try:
        commit = subprocess.run(
            ["git", "-C", str(SIROM_BACKEND), "rev-parse", "--short", "HEAD"],
            capture_output=True, text=True, timeout=10).stdout.strip() or None
    except Exception:
        pass
    return {"name": "SIROM (sampling-based iterative robust optimization; VRP-REP CVRP backend)",
            "backend_path": str(SIROM_BACKEND), "commit": commit,
            "url": os.environ.get("SIROM_URL", "https://doi.org/10.1016/j.eswa.2022.117337")}


def _sirom():
    """Import the sirom VRP backend lazily (keeps the module importable without it)."""
    if str(SIROM_BACKEND) not in sys.path:
        sys.path.insert(0, str(SIROM_BACKEND))
    import vrprep
    import cvrp
    return vrprep, cvrp


def cvrp_problem(name: str, k: Optional[int] = K_NODES, alpha: float = ALPHA_UNC,
                 mode: str = MODE, slug: str = SLUG):
    """Load a VRP-REP benchmark instance, subsample to k customers (``k=None`` keeps the
    FULL instance — the R1 no-subsample tier), and emit the interval-LP."""
    vrprep, cvrp = _sirom()
    inst = vrprep.load_instance(slug, name)
    sub = inst if k is None else vrprep.subsample(inst, k)
    # n_scenarios only feeds sirom's own solver options + its cell-budget guard; it does NOT affect
    # the interval-LP arrays we score. Keep it small so larger k (more vars/constraints) is admitted.
    if k is None:
        # Full-instance tier: sirom's MAX_VARS/MAX_CONSTRAINTS guard protects its HTTP
        # solver service from oversized jobs, but here build_request is used purely as a
        # LOCAL interval-LP builder (nothing is submitted to the service; the exact O(m)
        # aggregated eta scores the arrays in-process). Raise the guard for this call only.
        cvrp.MAX_VARS = max(cvrp.MAX_VARS, 5000)
        cvrp.MAX_CONSTRAINTS = max(cvrp.MAX_CONSTRAINTS, 6000)
        cvrp.CELL_BUDGET = max(cvrp.CELL_BUDGET, 200_000_000)
    built = cvrp.build_request(sub, mode=mode, alpha=alpha, n_scenarios=5)
    req = built.request
    prob = Problem.from_schema(req)
    return prob, np.array(req["objective"], dtype=float), set(req["integer_variables"]), inst.n


SOLVE_TIME_LIMIT = 15        # s/solve at k<=12 (solves finish in ~1s at k=8)
SOLVE_TIME_LIMIT_FULL = 120  # s/solve on full instances (no subsample) — attempted, honest


def _solve(obj: np.ndarray, A: np.ndarray, b: np.ndarray, iset: set, n: int,
           time_limit: int = SOLVE_TIME_LIMIT) -> Optional[np.ndarray]:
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
        p.solve(pulp.PULP_CBC_CMD(msg=0, timeLimit=time_limit))
        if pulp.LpStatus[p.status] != "Optimal":   # drop timed-out / infeasible solves (honest)
            return None
        return np.array([v.value() or 0.0 for v in xs])


def candidate_routes(prob: Problem, obj: np.ndarray, iset: set, seed: int,
                     l_levels: int = L_LEVELS, r_random: int = R_RANDOM,
                     time_limit: int = SOLVE_TIME_LIMIT) -> List[np.ndarray]:
    """Protection-level spectrum (nominal -> Soyster) + perturbed-cost/random-objective
    feasible vertices; deduplicated, weakly-feasible only — the CVRP analogue of h1's
    _candidate_solutions. R1: half the random draws perturb the TRUE cost vector
    (sigma in {0.1, 0.3, 1.0}), which yields near-optimal *distinct* routes far more
    reliably than pure random directions — the pool-enlargement fix for Major 7."""
    rng = np.random.default_rng(seed)
    A_mid = 0.5 * (prob.lb_A + prob.ub_A)
    b_mid = 0.5 * (prob.lb_b + prob.ub_b)
    raw: List[np.ndarray] = []
    for g in np.linspace(0.0, 1.0, l_levels):
        A_g = (1 - g) * A_mid + g * prob.ub_A
        b_g = (1 - g) * b_mid + g * prob.lb_b
        x = _solve(obj, A_g, b_g, iset, prob.n, time_limit)
        if x is not None:
            raw.append(x)
    sigmas = (0.1, 0.3, 1.0)
    for i in range(r_random):
        if i % 2 == 0:  # perturbed true cost: near-optimal alternative routes
            sigma = sigmas[(i // 2) % len(sigmas)]
            d = obj * (1.0 + sigma * rng.normal(size=prob.n))
        else:           # pure random direction: feasible-vertex diversity
            d = rng.normal(size=prob.n)
        x = _solve(d, A_mid, b_mid, iset, prob.n, time_limit)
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
    """eta_exact (the O(m) closed form — Q4's recompute) + eta (sampling estimator,
    kept as the cross-checked column) + baselines, sign-aligned so higher == more
    robust, plus realized Monte-Carlo robustness on an independent ground-truth sample."""
    A, b = sample_scenarios(prob, HARD_SCEN, HARD_SEED)
    Ag, bg = sample_scenarios(prob, GT_SCEN, GT_SEED)
    cols: Dict[str, list] = {k: [] for k in
                             ("eta", "eta_exact", "nvdic", "brittleness", "rrf",
                              "feasibility", "vr", "mv")}
    for x in sols:
        g = violation_tensor(prob, x, A, b)
        cols["eta"].append(float(compute_hardness_from_violations(g)["hardness"][0]))
        r = score(prob, x, ["hardness_aggregated", "brittleness", "nvdic", "rrf", "feasibility"])
        cols["eta_exact"].append(r["hardness_aggregated"]["value"])  # linear path, exact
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


def run(names: Optional[List[str]] = None, k: Optional[int] = K_NODES, alpha: float = ALPHA_UNC,
        mode: str = MODE, problems: Optional[list] = None, slug: str = SLUG,
        max_instances: Optional[int] = None, l_levels: Optional[int] = None,
        r_random: Optional[int] = None) -> Dict[str, Any]:
    """Score and analyse a set of CVRP instances. By default builds them from the benchmark via
    sirom; pass ``problems`` as a list of ``(name, Problem, objective, integer_set, full_n)`` to
    bypass sirom (e.g. vendored instances in CI).

    ``mode='demand'`` puts interval uncertainty on the right-hand side (additive); ``'travel_time'``
    puts it on the arc coefficients in the A matrix (multiplying the route variables) — the regime in
    which NVDIC's center/halfwidth depends on the route and can therefore rank candidates.
    ``slug`` selects the VRP-REP family; ``max_instances`` caps how many of its instances are used
    (an even stride over the sorted list — for the large families). ``k=None`` runs FULL instances
    (no subsample): candidate generation gets the long CBC time box and a smaller pool budget —
    exact eta stays O(m) there (the whole point of the R1 engine fix)."""
    full_tier = k is None
    time_limit = SOLVE_TIME_LIMIT_FULL if full_tier else SOLVE_TIME_LIMIT
    l_levels = l_levels if l_levels is not None else (9 if full_tier else L_LEVELS)
    r_random = r_random if r_random is not None else (20 if full_tier else R_RANDOM)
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
    # All tau analyses run on eta_exact (the O(m) closed form). The sampling estimator's
    # taus are kept side by side so the paper reports whether its conclusions survive (Q4).
    tau = {t: [] for t in TARGETS}            # exact-eta taus (rankable instances only)
    tau_smp = {t: [] for t in TARGETS}        # sampling-eta taus (same instances)
    pool_sizes_rankable = {t: [] for t in TARGETS}
    nonranking = {t: 0 for t in TARGETS}      # instances where the baseline is constant
    eta_vs_rate: List[float] = []             # exact eta vs realized shortfall rate
    eta_vs_mag: List[float] = []              # exact eta vs realized mean magnitude
    exact_vs_sampling: List[float] = []       # per-instance max |eta_exact - eta_sampling|
    per_instance: List[Dict[str, Any]] = []
    n_dropped = 0

    for idx, (name, prob, obj, iset, full_n) in enumerate(problems):
        sols = candidate_routes(prob, obj, iset, seed=1000 + idx,
                                l_levels=l_levels, r_random=r_random, time_limit=time_limit)
        if len(sols) < MIN_CANDIDATES:
            n_dropped += 1
            continue
        sc = _score_pool(prob, sols)
        exact_vs_sampling.append(float(np.max(np.abs(sc["eta_exact"] - sc["eta"]))))
        for t in TARGETS:
            if np.ptp(sc[t]) == 0.0:        # baseline assigns one value to every candidate
                nonranking[t] += 1
            else:
                tau[t].append(_tau(sc["eta_exact"], sc[t]))
                tau_smp[t].append(_tau(sc["eta"], sc[t]))
                pool_sizes_rankable[t].append(len(sols))
        t_rate = kendalltau(sc["eta_exact"], -sc["vr"]).statistic
        t_mag = kendalltau(sc["eta_exact"], -sc["mv"]).statistic
        if not np.isnan(t_rate):
            eta_vs_rate.append(float(t_rate))
        if not np.isnan(t_mag):
            eta_vs_mag.append(float(t_mag))
        per_instance.append({
            "instance": name, "full_customers": int(full_n),
            "subsampled_to": (int(k) if k is not None else "full"),
            "vars": int(prob.n), "constraints": int(prob.m), "n_candidates": len(sols),
            "eta_exact_vs_sampling_max_abs_delta": round(exact_vs_sampling[-1], 4),
            "tau_vs_brittleness": round(_tau(sc["eta_exact"], sc["brittleness"]), 4),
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
        s["sampling_estimator"] = _summ(tau_smp[t])   # Q4: do sampled conclusions survive?
        # Pool-size-stratified medians (Major 7: tau over 4-6 items is too coarse to pool).
        strata = {}
        sizes = np.array(pool_sizes_rankable[t])
        vals = np.array(tau[t])
        for lo, hi in POOL_STRATA:
            mask = (sizes >= lo) & (sizes <= hi)
            label = f"{lo}-{hi if hi < 10**9 else 'plus'}"
            strata[label] = {"n": int(mask.sum()),
                             "median": float(np.median(vals[mask])) if mask.any() else None}
        s["by_pool_size"] = strata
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
            "survives_on_sampling_estimator": (
                None if not tau_smp[t] else
                bool((np.median(tau_smp[t]) < TAU_REDUNDANT) == (s["median"] < TAU_REDUNDANT))),
        }
    validity = {"vs_realized_shortfall_rate": _summ(eta_vs_rate),
                "vs_realized_mean_magnitude": _summ(eta_vs_mag)}

    return {
        "config": {"benchmark": slug, "mode": mode, "n_instances": len(names), "n_scored": n_scored,
                   "n_dropped_below_min": n_dropped, "min_candidates": MIN_CANDIDATES,
                   "subsample_k": (k if k is not None else "full"), "alpha": alpha,
                   "l_levels": l_levels, "r_random": r_random, "solve_time_limit_s": time_limit,
                   "uncertainty": ("interval demand on the RHS (additive)" if mode == "demand"
                                   else "interval travel time in the A matrix (multiplies arcs)")
                                  + "; eta_exact via the O(m) closed form (K_j small), "
                                    "sampling estimator kept as cross-check",
                   "hardness_scenarios": HARD_SCEN, "gt_scenarios": GT_SCEN,
                   "sirom": sirom_provenance()},
        "exact_vs_sampling_max_abs_delta": (round(float(np.max(exact_vs_sampling)), 4)
                                            if exact_vs_sampling else None),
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
    # R1 full-instance tier (no subsample): exact eta is O(m); the binding cost was CBC
    # candidate generation (time-boxed at SOLVE_TIME_LIMIT_FULL; failures reported).
    # R4: the committed suite JSON's full-tier entry is produced by the heuristic pool
    # (`--full-heuristic`, run_full_tier_heuristic) — re-running the whole suite still
    # attempts the MILP path here and will overwrite it; re-apply --full-heuristic after.
    ("augerat-1995-set-a", None, 3),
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
            "exact_vs_sampling_max_abs_delta": res.get("exact_vs_sampling_max_abs_delta"),
            "brittleness": b("brittleness"), "nvdic": b("nvdic"),
            "rrf": b("rrf"), "feasibility": b("feasibility"),
            "validity_rate": {q: round(v["vs_realized_shortfall_rate"][q], 4)
                              for q in ("median", "ci_lower", "ci_upper")},
            "validity_magnitude": {q: round(v["vs_realized_mean_magnitude"][q], 4)
                                   for q in ("median", "ci_lower", "ci_upper")}}


def run_family_k(slug: str, k: Optional[int], max_instances: Optional[int] = None,
                 alpha: float = ALPHA_UNC) -> Dict[str, Any]:
    """Run both uncertainty regimes for one (family, k) and return the compact summary.
    ``k=None`` is the full-instance (no-subsample) tier."""
    out = {"slug": slug, "k": ("full" if k is None else k),
           "max_instances": max_instances, "alpha": alpha, "modes": {}}
    for mode in ("demand", "travel_time"):
        out["modes"][mode] = _compact(run(slug=slug, k=k, mode=mode,
                                           max_instances=max_instances, alpha=alpha))
    return out


# ------------- full-instance tier: heuristic route pools, no MILP (R4 Claim 13) -------------
#
# O tier full-instance do suite reportava "attempted; exceeded the MILP budget": gerar o
# pool de rotas candidatas via CBC no MILP MTZ de ~1000 binarias estoura qualquer orcamento
# de laptop. O ponto do tier, porem, e "pontuar candidatos significativos em escala real",
# nao rotear otimamente — entao o pool aqui e construido por heuristicas classicas de
# roteamento (Clarke-Wright savings + sweep polar + perturbacoes aleatorizadas), sem
# nenhum MILP, e cada rota e pontuada pelo eta agregado EXATO O(m) + baselines + ground
# truth amostrado (mesmas convencoes HARD_SEED/GT_SEED do resto do suite).

FULL_POOL_SEED = 20260613    # semente do pool heuristico full-tier (registrada em REPRODUCE.md)
FULL_POOL_TARGET = 20        # minimo de solucoes distintas e viaveis (nominal) no pool
FULL_INSTANCE = "A-n32-k05"  # a mesma instancia que o tier MILP tentou (1a da familia Set A)
# Espelho heuristico do espectro de protecao do k-tier (candidate_routes resolve o MILP em
# A_g/b_g de nominal a Soyster): no nivel g, as rotas sao construidas com capacidade efetiva
# Q/(1+g*alpha) e as cargas u / tempos t sao escalonados na taxa protegida (1+g*alpha) —
# exatamente o que uma solucao CBC do solve protegido em g satisfaz.
FULL_PROTECTION_LEVELS = (0.0, 0.25, 0.5, 0.75, 1.0)
FULL_MILP_NOTE = ("MILP pool attempted first and exceeded budget: CBC on the 1023-binary "
                  "MTZ MILP was killed by the host after >1h (120 s/solve cap). This entry "
                  "scores a HEURISTIC pool instead (savings+sweep, no MILP); the exact O(m) "
                  "aggregated eta itself evaluates in ~85 ms at m=1119.")


def _full_instance_geometry(name: str = FULL_INSTANCE, slug: str = SLUG):
    """Geometria nominal da instancia completa (sem subamostragem): coordenadas,
    demandas, capacidade Q, frota K e a matriz de distancias euclidianas — os dados
    que as heuristicas de roteamento consomem."""
    vrprep, cvrp = _sirom()
    inst = vrprep.load_instance(slug, name)
    xs = np.array([inst.depot_cx] + [c.cx for c in inst.customers], dtype=float)
    ys = np.array([inst.depot_cy] + [c.cy for c in inst.customers], dtype=float)
    dem = np.array([0.0] + [c.demand for c in inst.customers], dtype=float)
    D = np.hypot(xs[:, None] - xs[None, :], ys[:, None] - ys[None, :])
    return inst.n, dem, float(inst.capacity), int(cvrp.vehicles_needed(inst)), D, xs, ys


def _savings_routes(n: int, dem: np.ndarray, Q: float, D: np.ndarray,
                    rng: Optional[np.random.Generator] = None,
                    noise: float = 0.0) -> List[List[int]]:
    """Clarke-Wright (savings, versao paralela): comeca com uma rota por cliente e funde
    extremidades em ordem decrescente de saving s_ij = d_0i + d_0j - d_ij, respeitando a
    capacidade Q. ``noise`` multiplica cada saving por (1 + noise*U[-1,1]) — a
    randomizacao classica que gera roteamentos alternativos distintos por semente."""
    routes = {c: [c] for c in range(1, n + 1)}
    rid = {c: c for c in range(1, n + 1)}          # cliente -> id da rota
    load = {c: float(dem[c]) for c in range(1, n + 1)}
    pairs = [(i, j) for i in range(1, n + 1) for j in range(i + 1, n + 1)]
    sav = np.array([D[0, i] + D[0, j] - D[i, j] for i, j in pairs])
    if noise > 0.0 and rng is not None:
        sav = sav * (1.0 + noise * (2.0 * rng.random(sav.size) - 1.0))
    for idx in np.argsort(-sav):
        i, j = pairs[idx]
        ri, rj = rid[i], rid[j]
        if ri == rj or load[ri] + load[rj] > Q:
            continue
        A, B = routes[ri], routes[rj]
        if A[0] == i:                  # orienta A para terminar em i ...
            A = A[::-1]
        if A[-1] != i:
            continue                   # i e interior: nao e fusao de extremidade
        if B[-1] == j:                 # ... e B para comecar em j
            B = B[::-1]
        if B[0] != j:
            continue
        routes[ri] = A + B
        for c in B:
            rid[c] = ri
        load[ri] += load[rj]
        del routes[rj], load[rj]
    return [list(r) for r in routes.values()]


def _sweep_routes(n: int, dem: np.ndarray, Q: float, D: np.ndarray,
                  xs: np.ndarray, ys: np.ndarray,
                  start_angle: float, direction: int = 1) -> List[List[int]]:
    """Sweep (varredura polar): ordena os clientes pelo angulo em torno do deposito a
    partir de ``start_angle`` (sentido dado por ``direction``) e preenche rotas ate a
    capacidade; cada rota e depois sequenciada por vizinho-mais-proximo."""
    ang = np.arctan2(ys[1:] - ys[0], xs[1:] - xs[0])
    shifted = (ang - start_angle) % (2.0 * np.pi)
    if direction < 0:
        shifted = (2.0 * np.pi - shifted) % (2.0 * np.pi)
    routes: List[List[int]] = []
    cur: List[int] = []
    load = 0.0
    for c in (np.argsort(shifted) + 1):
        c = int(c)
        if cur and load + dem[c] > Q:
            routes.append(cur)
            cur, load = [], 0.0
        cur.append(c)
        load += float(dem[c])
    if cur:
        routes.append(cur)
    return [_nn_order(r, D) for r in routes]


def _nn_order(route: List[int], D: np.ndarray) -> List[int]:
    """Sequencia os clientes de uma rota por vizinho-mais-proximo a partir do deposito."""
    rem, out, cur = list(route), [], 0
    while rem:
        nxt = min(rem, key=lambda c: D[cur, c])
        out.append(nxt)
        rem.remove(nxt)
        cur = nxt
    return out


def _two_opt(route: List[int], D: np.ndarray) -> List[int]:
    """2-opt (primeira-melhora) no tour fechado deposito -> rota -> deposito; encurta a
    rota — o que tambem ajuda a viabilidade do limite de duracao no modo travel_time."""
    r = [0] + list(route) + [0]
    improved = True
    while improved:
        improved = False
        for a in range(len(r) - 3):
            for b in range(a + 2, len(r) - 1):
                delta = (D[r[a], r[b]] + D[r[a + 1], r[b + 1]]
                         - D[r[a], r[a + 1]] - D[r[b], r[b + 1]])
                if delta < -1e-9:
                    r[a + 1:b + 1] = r[a + 1:b + 1][::-1]
                    improved = True
    return r[1:-1]


def _repair_route_count(routes: List[List[int]], dem: np.ndarray, Q: float,
                        K: int) -> Optional[List[List[int]]]:
    """Reduz o numero de rotas para <= K (a linha de grau de saida do deposito) fundindo
    as rotas de menor carga quando a capacidade permite; None se nao conseguir."""
    routes = [list(r) for r in routes]
    while len(routes) > K:
        routes.sort(key=lambda r: float(dem[r].sum()))
        small = routes.pop(0)
        host = next((r for r in routes
                     if dem[r].sum() + dem[small].sum() <= Q), None)
        if host is not None:
            host.extend(small)
            continue
        for c in small:                       # realoca cliente a cliente
            host = next((r for r in routes if dem[r].sum() + dem[c] <= Q), None)
            if host is None:
                return None
            host.append(c)
    return routes


def _perturb_routes(routes: List[List[int]], dem: np.ndarray, Q: float,
                    rng: np.random.Generator, n_moves: int = 3) -> List[List[int]]:
    """Movimentos relocate/swap entre rotas (respeitando Q) — a perturbacao que
    diversifica o empacotamento de carga (e portanto a folga/robustez) do pool."""
    routes = [list(r) for r in routes]
    for _ in range(n_moves):
        if len(routes) < 2:
            break
        a, b = rng.choice(len(routes), size=2, replace=False)
        ra, rb = routes[int(a)], routes[int(b)]
        if not ra or not rb:
            continue
        ci = int(rng.integers(len(ra)))
        if rng.random() < 0.5:                # relocate ra[ci] -> rb
            c = ra[ci]
            if len(ra) > 1 and dem[rb].sum() + dem[c] <= Q:
                ra.pop(ci)
                rb.insert(int(rng.integers(len(rb) + 1)), c)
        else:                                 # swap ra[ci] <-> rb[cj]
            cj = int(rng.integers(len(rb)))
            c1, c2 = ra[ci], rb[cj]
            if (dem[ra].sum() - dem[c1] + dem[c2] <= Q
                    and dem[rb].sum() - dem[c2] + dem[c1] <= Q):
                ra[ci], rb[cj] = c2, c1
    return [r for r in routes if r]


def _routes_key(routes: List[List[int]]):
    """Chave canonica de dedup: cada rota orientada lexicograficamente (espelhos de
    direcao nao inflam o pool) e o conjunto de rotas ordenado."""
    return tuple(sorted(min(tuple(r), tuple(reversed(r))) for r in routes))


def heuristic_route_pool(name: str = FULL_INSTANCE, seed: int = FULL_POOL_SEED,
                         target: int = FULL_POOL_TARGET, slug: str = SLUG,
                         alpha: float = ALPHA_UNC,
                         levels=FULL_PROTECTION_LEVELS):
    """Pool de solucoes heuristico (SEM MILP) para a instancia completa. Para cada nivel
    de protecao g do espectro (o analogo heuristico do espectro CBC do k-tier): rotas por
    Clarke-Wright deterministico + sweep polar (6 angulos x 2 sentidos) + Clarke-Wright
    com savings ruidosos (2 niveis x 4 sorteios) + 12 perturbacoes relocate/swap, todas
    com capacidade efetiva Q/(1+g*alpha) — a rota e viavel sob a demanda g-protegida.
    Tudo deriva de UMA semente (``FULL_POOL_SEED``); dedup por chave canonica por nivel.
    Toda solucao e viavel nos dados NOMINAIS por construcao: <= K rotas, carga (na taxa
    g-protegida) <= Q por rota, cada cliente exatamente uma vez.
    Retorna (lista de pares (g, rotas), meta)."""
    n, dem, Q, K, D, xs, ys = _full_instance_geometry(name, slug)
    rng = np.random.default_rng(seed)
    pool: Dict[Any, Any] = {}
    per_level: Dict[float, int] = {}

    for g in levels:
        q_eff = Q / (1.0 + g * alpha)
        level_pool: Dict[Any, List[List[int]]] = {}

        def _add(routes: Optional[List[List[int]]]) -> None:
            if not routes:
                return
            routes = _repair_route_count(routes, dem, q_eff, K)
            if routes is None:
                return
            if any(dem[r].sum() > q_eff + 1e-9 for r in routes):
                return
            if sorted(c for r in routes for c in r) != list(range(1, n + 1)):
                return
            routes = [_two_opt(r, D) for r in routes]
            key = _routes_key(routes)
            if key not in level_pool:
                level_pool[key] = routes

        _add(_savings_routes(n, dem, q_eff, D))                  # CW deterministico
        for start in np.linspace(0.0, 2.0 * np.pi, 6, endpoint=False):
            for direction in (1, -1):                            # sweep polar
                _add(_sweep_routes(n, dem, q_eff, D, xs, ys, float(start), direction))
        for noise in (0.1, 0.3):                                 # CW com savings ruidosos
            for _ in range(4):
                _add(_savings_routes(n, dem, q_eff, D, rng=rng, noise=noise))
        base = [level_pool[k] for k in sorted(level_pool)]       # perturbacoes locais
        for _ in range(12):
            if not base:
                break
            src = base[int(rng.integers(len(base)))]
            _add(_perturb_routes(src, dem, q_eff, rng, n_moves=int(rng.integers(1, 5))))

        per_level[g] = len(level_pool)
        for key in sorted(level_pool):
            pool[(g, key)] = (g, level_pool[key])

    meta = {"n": n, "dem": dem, "Q": Q, "K": K, "D": D, "alpha": alpha,
            "pool_size": len(pool), "per_level": per_level,
            "seed": seed, "target": target}
    return [pool[k] for k in sorted(pool)], meta


def _routes_to_x(routes: List[List[int]], n: int, dem: np.ndarray, D: np.ndarray,
                 time_mode: bool, rate: float = 1.0) -> np.ndarray:
    """Converte um conjunto de rotas no vetor de decisao do MILP do sirom (mesmo layout
    de colunas de ``cvrp.build_request``): arcos binarios x_ij + cargas u_i cumulativas
    (+ tempos t_i cumulativos no modo travel_time), escalonados na taxa ``rate`` —
    ``rate = 1 + g*alpha`` e o agendamento g-protegido que uma solucao CBC do solve
    protegido em g satisfaz (em g=0, o agendamento nominal)."""
    n_arc = (n + 1) * n
    x = np.zeros(n_arc + n + (n if time_mode else 0))

    def arc(i: int, j: int) -> int:
        return i * n + (j - 1 if j > i else j)

    for r in routes:
        prev, u, t = 0, 0.0, 0.0
        for c in r:
            x[arc(prev, c)] = 1.0
            u += float(dem[c]) * rate
            x[n_arc + (c - 1)] = u
            if time_mode:
                t += float(D[prev, c]) * rate
                x[n_arc + n + (c - 1)] = t
            prev = c
        x[arc(prev, 0)] = 1.0
    return x


def _score_pool_full(prob: Problem, sols: List[np.ndarray]) -> Dict[str, np.ndarray]:
    """O ``_score_pool`` da instancia completa: MESMO protocolo (mesmas sementes
    HARD_SEED/GT_SEED, mesma caixa uniforme-independente, mesmas colunas), mas sorteando
    apenas as celulas de A com largura positiva — o tensor denso (N, m, n) do sampler
    generico ocuparia ~37 GB em (4000, 1119, 1023). Estatisticamente identico (a
    distribuicao por celula e a mesma); apenas o stream de realizacoes difere."""
    width_rows, width_cols = np.nonzero(prob.ub_A - prob.lb_A)
    lo_cells = prob.lb_A[width_rows, width_cols]
    hi_cells = prob.ub_A[width_rows, width_cols]

    def draws(n_scen: int, seed: int):
        rng = np.random.default_rng(seed)
        dA = lo_cells + (hi_cells - lo_cells) * rng.random((n_scen, width_rows.size))
        b = prob.lb_b + (prob.ub_b - prob.lb_b) * rng.random((n_scen, prob.m))
        return dA, b

    def violations(x: np.ndarray, dA: np.ndarray, b: np.ndarray) -> np.ndarray:
        base = prob.lb_A @ x                       # parte certa (avaliada em lb_A)
        g = base[None, :] - b                      # (N, m)
        if width_rows.size:
            w = (dA - lo_cells) * x[width_cols]    # contribuicao das celulas incertas
            gT = np.ascontiguousarray(g.T)
            np.add.at(gT, width_rows, w.T)         # acumula multiplas celulas por linha
            g = gT.T
        return g

    hard = draws(HARD_SCEN, HARD_SEED)
    gt = draws(GT_SCEN, GT_SEED)
    cols: Dict[str, list] = {k: [] for k in
                             ("eta", "eta_exact", "nvdic", "brittleness", "rrf",
                              "feasibility", "vr", "mv")}
    for x in sols:
        g = violations(x, *hard)
        cols["eta"].append(float(compute_hardness_from_violations(g)["hardness"][0]))
        r = score(prob, x, ["hardness_aggregated", "brittleness", "nvdic", "rrf", "feasibility"])
        cols["eta_exact"].append(r["hardness_aggregated"]["value"])
        cols["brittleness"].append(-r["brittleness"]["value"])
        cols["nvdic"].append(-r["nvdic"]["value"])
        cols["rrf"].append(r["rrf"]["value"])
        cols["feasibility"].append(r["feasibility"]["value"])
        gg = violations(x, *gt)
        cols["vr"].append(float((gg > 0.0).any(axis=1).mean()))
        cols["mv"].append(float(np.maximum(gg, 0.0).sum(axis=1).mean()))
    return {k: np.array(v) for k, v in cols.items()}


def run_full_tier_heuristic(name: str = FULL_INSTANCE, alpha: float = ALPHA_UNC,
                            seed: int = FULL_POOL_SEED, slug: str = SLUG) -> Dict[str, Any]:
    """Tier full-instance com pool HEURISTICO (R4 Claim 13): pontua a instancia completa
    nos DOIS regimes (demand: intervalos no RHS; travel_time: intervalos na matriz A,
    ambos alpha=0.15 como no k-tier) com as mesmas estatisticas por instancia do suite —
    tau_b do eta exato vs brittleness/NVDIC (onde rankeiam) e validade vs ground truth
    independente (GT_SEED). Retorna uma entrada compativel com ``breadth_table_rows``."""
    import time
    t0 = time.time()
    route_pool, meta = heuristic_route_pool(name, seed, slug=slug, alpha=alpha)
    entry: Dict[str, Any] = {
        "slug": slug, "k": "full", "max_instances": 1, "alpha": alpha,
        "instance": name,
        "pool": "heuristic (savings+sweep), no MILP",
        "pool_seed": seed,
        "pool_routes_distinct": meta["pool_size"],
        "pool_per_protection_level": {str(g): c for g, c in meta["per_level"].items()},
        "vehicles": meta["K"], "capacity": meta["Q"], "customers": meta["n"],
        "milp_note": FULL_MILP_NOTE,
        "modes": {},
    }

    def _one(v: Optional[float]) -> Dict[str, Any]:
        """Estatistica de UMA instancia: mediana == valor (mesma convencao do _summ)."""
        ok = v is not None and not np.isnan(v)
        r = round(float(v), 4) if ok else None
        return {"median": r, "ci_lower": r, "ci_upper": r}

    for mode in ("demand", "travel_time"):
        prob, _obj, _iset, _full_n = cvrp_problem(name, None, alpha, mode, slug)
        time_mode = mode == "travel_time"
        sols = []
        for g, routes in route_pool:
            x = _routes_to_x(routes, meta["n"], meta["dem"], meta["D"], time_mode,
                             rate=1.0 + g * alpha)
            # mesmo filtro do candidate_routes: descarta apenas o rotulo "infeasible"
            if feasibility(prob, x)["label"] == "infeasible":
                continue
            sols.append(x)
        block_base = {"pool_size": len(sols),
                      "pool_dropped_infeasible": meta["pool_size"] - len(sols),
                      "vars": int(prob.n), "constraints": int(prob.m)}
        if len(sols) < MIN_CANDIDATES:
            none3 = {"median": None, "ci_lower": None, "ci_upper": None,
                     "n_rankable": 0, "nonranking_fraction": None}
            entry["modes"][mode] = {
                **block_base, "n_scored": 0,
                "exact_vs_sampling_max_abs_delta": None,
                "brittleness": dict(none3), "nvdic": dict(none3),
                "rrf": dict(none3), "feasibility": dict(none3),
                "validity_rate": _one(None), "validity_magnitude": _one(None),
                "note": ("heuristic pool collapses under this regime's synthesized "
                         "duration limit; reported honestly (no numbers)"),
            }
            continue
        sc = _score_pool_full(prob, sols)

        def block(t: str) -> Dict[str, Any]:
            if np.ptp(sc[t]) == 0.0:        # baseline constante: nao rankeia (degenerado)
                return {"median": None, "ci_lower": None, "ci_upper": None,
                        "n_rankable": 0, "nonranking_fraction": 1.0}
            tau = _tau(sc["eta_exact"], sc[t])
            return {**_one(tau), "n_rankable": 1, "nonranking_fraction": 0.0}

        t_rate = kendalltau(sc["eta_exact"], -sc["vr"]).statistic
        t_mag = kendalltau(sc["eta_exact"], -sc["mv"]).statistic
        entry["modes"][mode] = {
            **block_base, "n_scored": 1,
            "exact_vs_sampling_max_abs_delta":
                round(float(np.max(np.abs(sc["eta_exact"] - sc["eta"]))), 4),
            "brittleness": block("brittleness"), "nvdic": block("nvdic"),
            "rrf": block("rrf"), "feasibility": block("feasibility"),
            "validity_rate": _one(None if np.isnan(t_rate) else float(t_rate)),
            "validity_magnitude": _one(None if np.isnan(t_mag) else float(t_mag)),
            "eta_exact_range": [round(float(sc["eta_exact"].min()), 4),
                                round(float(sc["eta_exact"].max()), 4)],
            "realized_rate_range": [round(float(sc["vr"].min()), 4),
                                    round(float(sc["vr"].max()), 4)],
        }
    entry["runtime_s"] = round(time.time() - t0, 1)
    return entry


def _run_worker_subprocess(job):
    """Run one (family,k) job as a fresh CLI subprocess (avoids the spawn-import pitfalls of a
    process pool; each subprocess is exactly the reproducible ``--family`` command)."""
    slug, k, mx = job
    script = str(Path(__file__).resolve())
    cmd = [sys.executable, script, "--family", slug, "--k", ("full" if k is None else str(k))]
    if mx:
        cmd += ["--max", str(mx)]
    proc = subprocess.run(cmd, capture_output=True, text=True,
                          cwd=str(Path(script).resolve().parents[1]),
                          env={**os.environ, "PYTHONWARNINGS": "ignore"})
    try:
        return json.loads(proc.stdout)
    except Exception:
        return {"slug": slug, "k": ("full" if k is None else k), "max_instances": mx,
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
    """Flatten the suite into one row per (family,k): the headline numbers for the paper table.
    Entries with ``"error"`` (a tier that produced no numbers) keep the legacy error row;
    the heuristic-pool full tier (``"pool": "heuristic ..."``) carries a marker flag so the
    emitters can annotate it (k printed as ``full^h``)."""
    rows = []
    for r in suite_json["suite"]:
        if "error" in r:
            rows.append({"family": _FAMILY_LABEL.get(r["slug"], r["slug"]), "k": r["k"],
                         "error": True})
            continue
        dm, tt = r["modes"]["demand"], r["modes"]["travel_time"]
        rows.append({
            "family": _FAMILY_LABEL.get(r["slug"], r["slug"]), "k": r["k"],
            "heuristic_pool": str(r.get("pool", "")).startswith("heuristic"),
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
            print(f"  {r['family']:<13}{str(r['k']):>5} | (error)"); continue
        def f(v): return "  n/a" if v is None else f"{v:5.2f}"
        def pct(v): return "    n/a" if v is None else f"{100*v:>6.0f}%"
        kd = f"{r['k']}^h" if r.get("heuristic_pool") else str(r["k"])
        print(f"  {r['family']:<13}{kd:>6} | {r['dem_n']:>10}{f(r['dem_brit']):>7}"
              f"{pct(r['dem_nvdic_nonrank']):>8} | {r['tt_n']:>10}{f(r['tt_brit']):>7}"
              f"{f(r['tt_nvdic']):>7}{pct(r['tt_nvdic_nonrank']):>8} | "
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
    ap.add_argument("--k", default=str(K_NODES),
                    help="subsample size, or 'full' for the no-subsample tier")
    ap.add_argument("--max", type=int, default=None, help="cap instances (large families)")
    ap.add_argument("--suite", action="store_true", help="run the whole breadth suite (parallel)")
    ap.add_argument("--full-heuristic", action="store_true",
                    help="run ONLY the full-instance tier with the heuristic (no-MILP) route "
                         "pool and update results/case_cvrp_suite.json in place")
    ap.add_argument("--breadth-figure", metavar="JSON",
                    help="regenerate the breadth figure + table from an existing suite JSON")
    args = ap.parse_args()

    if args.family:                      # worker: print ONLY compact JSON for one (family, k)
        k = None if str(args.k) == "full" else int(args.k)
        print(json.dumps(run_family_k(args.family, k, args.max)))
        return 0
    if args.full_heuristic:              # R4 Claim 13: so o tier full, pool heuristico
        import time
        t0 = time.time()
        suite_path = RESULTS_DIR / "case_cvrp_suite.json"
        res = json.loads(suite_path.read_text())
        entry = run_full_tier_heuristic()
        for i, r in enumerate(res["suite"]):           # substitui a entrada full-tier
            if r.get("k") == "full":
                res["suite"][i] = entry
                break
        else:
            res["suite"].append(entry)
        suite_path.write_text(json.dumps(res, indent=2) + "\n")
        print(f"full-instance tier (heuristic pool, no MILP) on {entry['instance']}: "
              f"{entry['pool_routes_distinct']} distinct nominal-feasible solutions "
              f"in {time.time()-t0:.0f}s -> {suite_path}")
        for mode, blk in entry["modes"].items():
            print(f"  [{mode}] scored {blk['pool_size']} candidates "
                  f"(m={blk['constraints']}, n_vars={blk['vars']}): "
                  f"tau_brit={blk['brittleness']['median']} tau_nvdic={blk['nvdic']['median']} "
                  f"valid_mag={blk['validity_magnitude']['median']} "
                  f"exact-vs-sampling delta={blk['exact_vs_sampling_max_abs_delta']}")
        _print_breadth(res)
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
