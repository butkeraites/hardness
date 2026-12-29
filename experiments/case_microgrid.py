"""Closed-form microgrid-sizing case study (Track 1), redesigned for revision R1.

The submitted version was confounded (referee Major 7): the five plans spanned costs
50.5–56.2 (an 11% spread, described as "essentially equal"), and the realized-robustness
ranking coincided exactly with the cost ranking — "rank by capital cost" scored a
Spearman rho of 1.00 with the ground truth, equal to eta and with no probability theory
at all. This redesign:

1. makes a genuine ISO-COST FRONTIER the primary panel
   (``hardness_fechado.microgrid_isocost_plans``: identical capital cost by
   construction, solar share swept 0 -> 1), where cost is constant and hence formally
   non-ranking — any separation comes from the uncertainty structure;
2. keeps the original five plans as a clearly-labeled SECONDARY panel ("cost-graded"),
   with COST AS AN EXPLICIT COMPETITOR column that reproduces the referee's confound
   verbatim (the rho = 1.00 is printed, not hidden);
3. co-reports P(violation) next to eta everywhere (referee Major 8): the closed form
   yields per-constraint P(Z_j > 0) = 1 - F_j(0) for free, plus the row-independent
   P(any violation); the MC realized rate is the independent check;
4. emits the per-constraint NVDIC components so the paper can SHOW the NVDIC = 0
   computation for weakly feasible plans (referee Minor 8).

THE INSTANCE IS AN ILLUSTRATION. Its numbers were searched until eta agreed with the realized
ranking (see ``microgrid_sizing_problem``), so nothing here is evidence that eta decides
better; ``case_microgrid_sites.py`` (public data, rule fixed beforehand) is.

Headlines are computed from the data, never hard-coded: whatever the frontier shows is
what the JSON (and the paper) reports.

Run: python experiments/case_microgrid.py
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict

import numpy as np
from scipy.stats import spearmanr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem, score
from baselines.cost import make_cost_scorer
from baselines.tolerance import SOLVER_TOL
from experiments.sampler import sample_scenarios, violation_tensor
from hardness_com_sampling import compute_hardness_from_violations
from hardness_fechado import microgrid_isocost_plans, microgrid_sizing_problem

RESULTS_DIR = Path(__file__).resolve().parent / "results"
IMG_DIR = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "img"

XCHECK_SEED = 20260607      # closed-form vs sampling cross-check
XCHECK_SCENARIOS = 200_000
EVAL_SEED = 99_991          # independent realized-robustness ground truth
EVAL_SCENARIOS = 200_000
ISOCOST_BUDGET = 50.0       # frontier capital budget (registered in REPRODUCE.md)
RD = 6                      # decimal rounding for cross-architecture stability

BASELINE_NAMES = ["brittleness", "nvdic", "rrf", "feasibility", "gamma", "cost"]


def _problem(inst: Dict[str, Any]) -> Problem:
    return Problem(lb_A=inst["lb_A"], ub_A=inst["ub_A"], lb_b=inst["lb_b"], ub_b=inst["ub_b"])


def _score_panel(inst: Dict[str, Any], prob: Problem, plans: Dict[str, np.ndarray],
                 Ax: np.ndarray, bx: np.ndarray, Ag: np.ndarray, bg: np.ndarray,
                 ) -> Dict[str, Dict[str, Any]]:
    calc, cost = inst["calc"], inst["cost"]
    rows: Dict[str, Dict[str, Any]] = {}
    for name, x in plans.items():
        x = np.asarray(x, dtype=float)
        res_w = calc.hardness(x, mode="weighted")
        res_a = calc.hardness(x, mode="aggregated")
        pis = np.asarray(res_a["pis"], dtype=float)
        gx = violation_tensor(prob, x, Ax, bx)
        eta_smp = float(compute_hardness_from_violations(gx)["hardness"][0])

        sc = score(prob, x, BASELINE_NAMES)
        gg = violation_tensor(prob, x, Ag, bg)
        viol_rate = float((gg > 0.0).any(axis=1).mean())
        exp_shortfall = float(np.maximum(gg, 0.0).sum(axis=1).mean())

        rows[name] = dict(
            capacity_MW=dict(zip(inst["var_names"], [float(v) for v in x])),
            cost=round(float(cost @ x), RD),
            eta_weighted=round(float(res_w["eta"]), RD),
            eta_aggregated=round(float(res_a["eta"]), RD),
            eta_sampling=round(eta_smp, RD),
            # Major 8: eta is a magnitude statement — always co-report P(violation).
            p_violation_per_constraint=[round(float(v), RD)
                                        for v in res_w["p_violation_per_constraint"]],
            p_violation_any_independent=round(float(1.0 - np.prod(pis)), RD),
            expected_violation_per_constraint=[round(float(v), RD)
                                               for v in res_w["expected_violation_per_constraint"]],
            brittleness=round(float(sc["brittleness"]["value"]), RD),
            nvdic=round(float(sc["nvdic"]["value"]), RD),
            nvdic_components=sc["nvdic"]["components_per_constraint"],
            rrf=round(float(sc["rrf"]["value"]), RD),
            gamma=round(float(sc["gamma"]["value"]), RD),
            feasibility=int(sc["feasibility"]["value"]),
            realized_violation_rate=round(viol_rate, RD),
            realized_expected_shortfall=round(exp_shortfall, RD),
        )
    return rows


# (medida -> higher_is_better) das colunas do painel; orientacao igual a do REGISTRY.
_PANEL_MEASURES = dict(
    eta_weighted=True,
    eta_aggregated=True,
    brittleness=False,
    gamma=True,
    rrf=True,
    nvdic=False,
    feasibility=True,
    # O baseline do confound do referee: "rank por custo de capital: mais gasto,
    # mais robusto" — gasto como proxy de robustez (maior = melhor). No painel
    # legado isso imprime o rho = 1.00 verbatim; na fronteira e non-ranking (None).
    cost_spend_proxy=True,
)
_PANEL_ORACLES = ("realized_violation_rate", "realized_expected_shortfall")


def _panel_headline(rows: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Data-driven headline for one panel: who each measure picks, and each measure's
    Spearman rho against realized robustness (higher rho = tracks the ground truth).

    Divulgacao completa (referee R2, II.B): o rho e reportado para AMBOS os oraculos
    (taxa de violacao realizada; shortfall esperado realizado) em AMBOS os pools
    (painel completo; subpool nominalmente viavel), nunca so na celula favoravel."""
    feas = {n: r for n, r in rows.items() if r["feasibility"] >= 1}
    pools = dict(full_panel=rows, feasible_only=feas if feas else rows)

    def _rho(pool: Dict[str, Dict[str, Any]], measure: str, oracle: str) -> Any:
        names = list(pool)
        key = "cost" if measure == "cost_spend_proxy" else measure
        vals = np.array([float(pool[n][key]) for n in names])
        target = np.array([float(pool[n][oracle]) for n in names])
        v = vals if _PANEL_MEASURES[measure] else -vals
        if np.ptp(v) == 0.0 or np.ptp(target) == 0.0:
            return None  # non-ranking on this panel (degenerate — reported, not scored)
        return round(float(spearmanr(v, -target).statistic), RD)

    spearman = {
        pool_name: {
            "n": len(pool),
            "plans": sorted(pool),
            "by_oracle": {
                oracle: {m: _rho(pool, m, oracle) for m in _PANEL_MEASURES}
                for oracle in _PANEL_ORACLES
            },
        }
        for pool_name, pool in pools.items()
    }

    pool = pools["feasible_only"]
    cost = np.array([pool[n]["cost"] for n in pool])
    return dict(
        n_feasible=len(feas),
        # eta-best by the PRIMARY engine (weighted, p_j = 1/m); aggregated reported too.
        eta_best=max(pool, key=lambda n: pool[n]["eta_weighted"]),
        eta_aggregated_best=max(pool, key=lambda n: pool[n]["eta_aggregated"]),
        brittleness_best=min(pool, key=lambda n: pool[n]["brittleness"]),
        # melhor realizado, um por oraculo — os dois NAO coincidem em geral
        # ("two numbers, two questions", paper §3.5).
        realized_best=min(pool, key=lambda n: pool[n]["realized_expected_shortfall"]),
        realized_rate_best=min(pool, key=lambda n: pool[n]["realized_violation_rate"]),
        cost_constant=bool(np.ptp(cost) < 1e-9),
        spearman=spearman,
        # Celula historica do headline (subpool viavel x oraculo de magnitude),
        # mantida para compatibilidade; e UMA celula da matriz acima.
        spearman_vs_realized={
            m: spearman["feasible_only"]["by_oracle"]["realized_expected_shortfall"][m]
            for m in ("eta_weighted", "eta_aggregated", "brittleness",
                      "cost_spend_proxy", "gamma")
        },
        nvdic_all_zero_feasible=bool(all(r["nvdic"] == 0.0 for r in feas.values()))
        if feas else None,
    )


# --------------------------------------------------------------- otimizacao
# Epilogo de otimizacao (E9-S14): RC(tau) e maximin-eta sobre a MESMA instancia,
# tratando eta como restricao/objetivo de projeto (secao "Optimization over
# hardness" do paper) em vez de score a posteriori. Backbone firme fixo
# [diesel=3, bateria=1]; decisao livre z = (x_solar, x_eolica) >= 0.
OPT_TAUS = (0.50, 0.70, 0.80, 0.90, 0.95, 0.99)
OPT_BISECT_ITERS = 20
OPT_LAMBDA_TAU = 0.90        # tau em que os precos duais sao citados na prosa
_BACKBONE = np.array([3.0, 1.0])


def _opt_x4(z: np.ndarray) -> np.ndarray:
    return np.array([z[0], z[1], _BACKBONE[0], _BACKBONE[1]])


def _opt_ghat(c, x4: np.ndarray) -> float:
    return float(np.maximum(c.a_lo * x4, c.a_hi * x4).sum() - c.b_lo)


def _opt_phi(c, x4: np.ndarray) -> float:
    """phi_j = E[Z_j^+] exato (identidade media-violacao) para uma restricao."""
    from hardness_fechado import OPUUHardness
    g = _opt_ghat(c, x4)
    if g <= 0:
        return 0.0
    h = OPUUHardness([c], weights=np.array([1.0])).hardness(x4, mode="weighted")
    return g * (1.0 - float(h["eta"]))


def _opt_slack(c, z: np.ndarray, tau: float) -> float:
    """Folga da meta eta_j >= tau, com [ghat]^+: um plano que nunca falha tem folga 0 (viavel)."""
    x4 = _opt_x4(z)
    return (1 - tau) * max(_opt_ghat(c, x4), 0.0) - _opt_phi(c, x4)


def _opt_grad_phi(c, z: np.ndarray, h: float = 1e-4) -> np.ndarray:
    """Gradiente de phi_j em z (coords livres) por diferencas centrais da forma fechada."""
    g = np.zeros(2)
    for i in range(2):
        e = np.zeros(2)
        e[i] = h
        g[i] = (_opt_phi(c, _opt_x4(z + e)) - _opt_phi(c, _opt_x4(z - e))) / (2 * h)
    return g


def optimization_epilogue(inst: Dict[str, Any]) -> Dict[str, Any]:
    from scipy.optimize import linprog, minimize

    cons = inst["constraints"]
    cost_free = inst["cost"][:2]                       # (solar, eolica)
    fixed_cost = float(inst["cost"][2:] @ _BACKBONE)   # backbone: 5.5

    # Soyster LP nas coords livres: pior caso de cada periodo (CF minimo).
    # a_hi = coeficientes negados superiores => linha pior-caso a_hi.x <= b_lo.
    A_ub = np.array([[c.a_hi[0], c.a_hi[1]] for c in cons])
    b_ub = np.array([c.b_lo - c.a_hi[2] * _BACKBONE[0] - c.a_hi[3] * _BACKBONE[1]
                     for c in cons])
    res = linprog(cost_free, A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * 2, method="highs")
    z_soy, soyster_cost = res.x, float(res.fun) + fixed_cost

    def solve_rc(tau: float, z0: np.ndarray):
        cons_nl = [{"type": "ineq",
                    "fun": (lambda z, cj=cj: _opt_slack(cj, z, tau))}
                   for cj in cons]
        r = minimize(lambda z: cost_free @ z, z0, method="SLSQP",
                     bounds=[(0, 500)] * 2, constraints=cons_nl,
                     options={"maxiter": 400, "ftol": 1e-10})
        return r.x, float(r.fun) + fixed_cost

    taus, costs, lambdas, prices, resid = list(OPT_TAUS), [], [], [], []
    zprev = z_soy * 1.0
    for tau in OPT_TAUS:
        z, ct = solve_rc(tau, zprev)
        costs.append(ct)
        zprev = z
        # multiplicadores via estacionariedade: c = sum_j lambda_j[(1-tau) abar_j - grad phi_j]
        # nas coords livres interiores (z > 0); colunas = restricoes ATIVAS, nnls p/ lambda >= 0.
        # Uma linha com g_j <= 0 (fortemente viavel) tem residuo 0 por definicao sem ser
        # ativa: eta_j = 1 > tau. So g_j > 0 pode ter preco.
        act = [j for j, cj in enumerate(cons)
               if _opt_ghat(cj, _opt_x4(z)) > SOLVER_TOL and abs(_opt_slack(cj, z, tau)) < 1e-4 * (1 + abs(cost_free @ z))]
        lam = np.zeros(len(cons))
        rr = float("nan")
        if act:
            # colunas: restricoes de hardness ativas + normais dos limites z_i >= 0 ativos
            M = np.column_stack([(1 - tau) * cons[j].a_hi[:2] - _opt_grad_phi(cons[j], z)
                                 for j in act]
                                + [np.eye(2)[i] for i in range(2) if z[i] <= SOLVER_TOL])
            from scipy.optimize import nnls
            sol, rr = nnls(M, cost_free)
            for k, j in enumerate(act):
                lam[j] = sol[k]
        lambdas.append([round(float(v), RD) for v in lam])
        prices.append([round(float(lam[j] * max(_opt_ghat(cons[j], _opt_x4(z)), 0.0)), RD)
                       for j in range(len(cons))])
        resid.append(round(float(rr), RD))

    # maximin-eta sob o orcamento iso-custo (mesmo budget do painel fronteira)
    def feasible(tau: float):
        cons_nl = [{"type": "ineq",
                    "fun": (lambda z, cj=cj: _opt_slack(cj, z, tau))}
                   for cj in cons]
        cons_nl.append({"type": "ineq",
                        "fun": lambda z: ISOCOST_BUDGET - fixed_cost - cost_free @ z})
        r = minimize(lambda z: 0.0, z_soy * 0.3, method="SLSQP",
                     bounds=[(0, 500)] * 2, constraints=cons_nl,
                     options={"maxiter": 300, "ftol": 1e-10})
        ok = bool(r.success) and all(cc["fun"](r.x) >= -1e-6 for cc in cons_nl)
        return ok, r.x

    lo, hi, z_star = 0.0, 1.0, z_soy * 0.3
    for _ in range(OPT_BISECT_ITERS):
        mid = 0.5 * (lo + hi)
        ok, zm = feasible(mid)
        if ok:
            lo, z_star = mid, zm
        else:
            hi = mid
    renew_budget = ISOCOST_BUDGET - fixed_cost
    # A bissecao certifica tau*, mas devolve um ponto QUALQUER do ultimo conjunto viavel.
    # O otimizador sai da maximizacao direta de min_j eta_j na reta orcamentaria (o gasto
    # e todo usado: mais capacidade nunca reduz eta_j), quase-concava em s.
    from scipy.optimize import minimize_scalar

    def on_budget(s_mw: float) -> np.ndarray:
        return np.array([s_mw, (renew_budget - cost_free[0] * s_mw) / cost_free[1]])

    def min_eta(s_mw: float) -> float:
        x4 = _opt_x4(on_budget(s_mw))
        return min(1.0 if _opt_ghat(c, x4) <= 0 else 1.0 - _opt_phi(c, x4) / _opt_ghat(c, x4)
                   for c in cons)

    top = minimize_scalar(lambda v: -min_eta(v), bounds=(0.0, renew_budget / cost_free[0]),
                          method="bounded", options={"xatol": 1e-9})
    if abs(-top.fun - lo) > 1e-5:
        raise RuntimeError(f"maximin: bissecao {lo} e busca direta {-top.fun} divergem")
    z_star = on_budget(float(top.x))
    solar_cost_share = float(cost_free[0] * z_star[0] / renew_budget)

    return dict(
        taus=taus,
        costs=[round(v, RD) for v in costs],
        soyster_cost=round(soyster_cost, RD),
        soyster_z=[round(float(v), RD) for v in z_soy.tolist()],
        lambdas_per_tau=lambdas,
        prices_per_tau=prices,                  # lambda_j * ghat_j = dc*/dtau_j
        stationarity_residual=resid,
        lambda_tau=OPT_LAMBDA_TAU,
        maximin=dict(budget=ISOCOST_BUDGET, bisect_iters=OPT_BISECT_ITERS,
                     tau_star=round(lo, RD),
                     z_star=[round(float(v), RD) for v in z_star.tolist()],
                     solar_cost_share=round(solar_cost_share, RD)),
    )


def run(xcheck_scenarios: int = XCHECK_SCENARIOS, eval_scenarios: int = EVAL_SCENARIOS,
        xcheck_seed: int = XCHECK_SEED, eval_seed: int = EVAL_SEED) -> Dict[str, Any]:
    inst = microgrid_sizing_problem()
    prob = _problem(inst)
    make_cost_scorer(inst["cost"])  # register the explicit competitor for this run

    Ax, bx = sample_scenarios(prob, xcheck_scenarios, xcheck_seed)
    Ag, bg = sample_scenarios(prob, eval_scenarios, eval_seed)

    frontier_plans = microgrid_isocost_plans(budget=ISOCOST_BUDGET)
    frontier = _score_panel(inst, prob, frontier_plans, Ax, bx, Ag, bg)
    legacy = _score_panel(inst, prob, inst["plans"], Ax, bx, Ag, bg)

    xcheck_max_delta = max(
        abs(r["eta_aggregated"] - r["eta_sampling"])
        for r in list(frontier.values()) + list(legacy.values())
    )

    return dict(
        config=dict(xcheck_seed=xcheck_seed, xcheck_scenarios=xcheck_scenarios,
                    eval_seed=eval_seed, eval_scenarios=eval_scenarios,
                    isocost_budget=ISOCOST_BUDGET,
                    periods=[p["name"] for p in inst["periods"]]),
        closed_form_vs_sampling_max_abs_delta=round(float(xcheck_max_delta), RD),
        frontier=dict(plans=frontier, headline=_panel_headline(frontier),
                      note="primary panel: identical capital cost by construction; "
                           "cost is non-ranking here"),
        legacy=dict(plans=legacy, headline=_panel_headline(legacy),
                    note="secondary panel: the submitted cost-graded plans; the cost "
                         "column makes the referee's confound explicit"),
        optimization=optimization_epilogue(inst),
    )


def _figure(res: Dict[str, Any]) -> None:
    """Empirical shortfall CDF for the frontier's eta-best vs brittleness-best plans
    (the reversal pair, when they differ; otherwise the frontier endpoints)."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    inst = microgrid_sizing_problem()
    prob = _problem(inst)
    plans = microgrid_isocost_plans(budget=ISOCOST_BUDGET)
    Ag, bg = sample_scenarios(prob, EVAL_SCENARIOS, EVAL_SEED)
    IMG_DIR.mkdir(parents=True, exist_ok=True)

    h = res["frontier"]["headline"]
    pair = [h["realized_best"], h["brittleness_best"]]
    if pair[0] == pair[1]:
        names = list(plans)
        pair = [names[0], names[-1]]
    plt.figure(figsize=(7.0, 4.3))
    for name, (color, ls) in zip(pair, [("#1f77b4", "-"), ("#d62728", "--")]):
        x = plans[name]
        g = violation_tensor(prob, x, Ag, bg)
        S = np.maximum(g, 0.0).sum(axis=1)
        beta = float(np.maximum(g, 0.0).max(axis=0).sum())
        s_sorted = np.sort(S)
        cdf = np.arange(1, s_sorted.size + 1) / s_sorted.size
        eta = res["frontier"]["plans"][name]["eta_aggregated"]
        plt.plot(s_sorted, cdf, color=color, ls=ls, lw=2,
                 label=f"{name.replace('_', ' ')} (η={eta:.3f}, β={beta:.1f})")
        plt.axvline(beta, color=color, ls=":", lw=1, alpha=0.7)
    plt.xlabel("Total supply shortfall $S=\\sum_j (g_j)_+$ across the two critical periods (MW)")
    plt.ylabel("Empirical CDF  $\\widehat{F}_S$")
    plt.title("Iso-cost frontier: the shortfall distribution separates plans\n"
              "that capital cost cannot rank")
    plt.legend(loc="lower right", fontsize=9)
    plt.grid(alpha=0.3)
    plt.tight_layout()
    out = IMG_DIR / "microgrid_shortfall_cdf.png"
    plt.savefig(out, dpi=150)
    plt.close()
    print(f"  figure -> {out}")


def _figure_price_of_hardness(res: Dict[str, Any]) -> None:
    """Curva preco-da-hardness do RC(tau) na microrrede, com a assintota Soyster
    (E9-S14): custo minimo de capital para garantir eta_j >= tau nos dois periodos."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    opt = res["optimization"]
    IMG_DIR.mkdir(parents=True, exist_ok=True)
    plt.figure(figsize=(7.0, 4.3))
    plt.plot(opt["taus"], opt["costs"], "o-", color="#1f77b4", lw=2,
             label=r"$c^*(\tau)$: min capital cost s.t. $\eta_j\geq\tau$ (both periods)")
    plt.axhline(opt["soyster_cost"], color="#d62728", ls="--", lw=1.5,
                label=f"Soyster (worst-case) cost = {opt['soyster_cost']:.1f}")
    mm = opt["maximin"]
    plt.axvline(mm["tau_star"], color="#2ca02c", ls=":", lw=1.5,
                label=(rf"maximin $\tau^*={mm['tau_star']:.3f}$ at the iso-cost "
                       rf"budget {mm['budget']:.0f}"))
    plt.xlabel(r"required hardness level $\tau$")
    plt.ylabel("optimal capital cost")
    plt.title("Price of hardness on the microgrid: RC($\\tau$) interpolates\n"
              "from the unprotected sizing to the Soyster counterpart")
    plt.legend(loc="upper left", fontsize=9)
    plt.grid(alpha=0.3)
    plt.tight_layout()
    out = IMG_DIR / "microgrid_price_of_hardness.png"
    plt.savefig(out, dpi=150)
    plt.close()
    print(f"  figure -> {out}")


def _print_panel(title: str, panel: Dict[str, Any]) -> None:
    print(f"\n  {title}")
    print(f"  {'plan':<18}{'cost':>6}{'ηwgt':>7}{'ηagg':>7}{'P(any)':>8}"
          f"{'brit':>7}{'γ':>6}{'feas':>6}{'viol%':>8}{'E[short]':>9}")
    order = sorted(panel["plans"], key=lambda k: -panel["plans"][k]["eta_aggregated"])
    for name in order:
        r = panel["plans"][name]
        print(f"  {name:<18}{r['cost']:6.1f}{r['eta_weighted']:7.3f}{r['eta_aggregated']:7.3f}"
              f"{r['p_violation_any_independent']:8.3f}{r['brittleness']:7.2f}"
              f"{r['gamma']:6.2f}{r['feasibility']:6d}"
              f"{100 * r['realized_violation_rate']:7.1f}%"
              f"{r['realized_expected_shortfall']:9.3f}")
    h = panel["headline"]
    print(f"    headline: eta_best={h['eta_best']}  brittleness_best={h['brittleness_best']}  "
          f"realized_best={h['realized_best']}")
    print(f"    Spearman vs realized: {h['spearman_vs_realized']}  "
          f"(cost constant: {h['cost_constant']})")


def _main() -> int:
    res = run()
    RESULTS_DIR.mkdir(exist_ok=True)
    (RESULTS_DIR / "case_microgrid.json").write_text(json.dumps(res, indent=2) + "\n")

    print("Microgrid sizing case study — iso-cost frontier (primary) + legacy panel:")
    print(f"  closed-form vs sampling max|Δ| = {res['closed_form_vs_sampling_max_abs_delta']}")
    _print_panel("ISO-COST FRONTIER (cost identical by construction)", res["frontier"])
    _print_panel("LEGACY COST-GRADED PLANS (the confound, made explicit)", res["legacy"])
    opt = res["optimization"]
    print("\n  OPTIMIZATION EPILOGUE (RC(tau) + maximin, E9-S14)")
    print("  tau:    " + "  ".join(f"{t:7.2f}" for t in opt["taus"]))
    print("  c*(tau):" + "  ".join(f"{c:7.1f}" for c in opt["costs"]))
    print(f"  Soyster cost: {opt['soyster_cost']:.1f}  (z_soy={opt['soyster_z']})")
    print("  dual prices dc*/dtau_j (summer, winter) per tau: "
          + str(opt["prices_per_tau"]))
    mm = opt["maximin"]
    print(f"  maximin at budget {mm['budget']}: tau*={mm['tau_star']:.4f}, "
          f"z*={mm['z_star']} (solar cost share {mm['solar_cost_share']:.2f})")
    _figure(res)
    _figure_price_of_hardness(res)
    print(f"\n  results -> {RESULTS_DIR / 'case_microgrid.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
