"""Chance-constraint feasibility scorer (E4-S04), single-quantile — EXATO (R4, Claim 7).

A chance constraint accepts a solution if it stays feasible with probability >= 1-ε.
For the aggregate violation S = sum_j (a_j·x - b_j)^+ over the interval uncertainty, the
single-quantile criterion at level ε is the (1-ε)-quantile of S: the violation level the
solution stays under except with probability ε. The solution is chance-ε-feasible iff that
quantile is <= 0 (S >= 0 q.c., entao "<= 0" significa "= 0"). Reported at
ε ∈ {0.01, 0.05, 0.10}; the headline scalar is the ε = 0.05 quantile (lower = more robust).

Caminho primario (exato): o quantil e a inversa da CDF agregada F_S
(observacao ``rem:FS`` do artigo; ``OPUUHardness.aggregate_cdf``), construida em forma fechada sob a mesma Assuncao 1 de
independencia entre restricoes que o caminho amostrado ja usava (os cenarios eram sorteados
independentemente). Sem amostragem, sem seed.

Fallback em escala (``AggregateCDFIntractable``: > 12 restricoes ativas ou produto de
termos excessivo): quantis EXATOS por restricao com agregacao de Bonferroni,
Q(1-ε) = Σ_j q_j^+(1-ε/m), um limitante superior provavel do quantil de S
(uniao: P(S > Σ_j q_j(1-ε/m)) <= Σ_j P(Z_j^+ > q_j(1-ε/m)) <= ε), exato em m=1 e
conservador em geral. Alternativa rejeitada: a soma comonotona Σ_j q_j(1-ε), que nao
limita o quantil de S em nenhuma direcao sob independencia.

A versao Monte-Carlo anterior sobrevive como cross-check registrado: ``chance_sampled``.

Distinct from hardness by construction: η integrates the *whole* violation CDF, while the
chance criterion reads a *single* tail quantile — so the two rank solutions differently.
"""

from __future__ import annotations

from typing import Any, Dict

import numpy as np

from hardness_fechado import AggregateCDFIntractable, OPUUHardness

from . import Problem, Scorer, register
from ._sampling import aggregate_violations
from .hardness import _constraints

EPSILONS = (0.01, 0.05, 0.10)


def chance(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    xv = np.asarray(x, dtype=float).reshape(-1)
    # Linhas sem violacao possivel (sup g_j <= 0, na tolerancia do solver) dao Z_j^+ = 0.
    active = np.flatnonzero(problem.violation_bounds(xv)[1] > 0.0)
    if active.size == 0:
        zero = {str(eps): 0.0 for eps in EPSILONS}
        return {"method": "exact_fs", "violation_prob": 0.0, "value": 0.0,
                "quantiles": zero, "chance_feasible": {k: True for k in zero}}
    all_rows = _constraints(problem)
    calc = OPUUHardness([all_rows[j] for j in active])
    try:
        cdf = calc.aggregate_cdf(xv)
        quantiles = {eps: float(cdf.quantile(1.0 - eps)) for eps in EPSILONS}
        out: Dict[str, Any] = {
            "method": "exact_fs",
            "violation_prob": float(1.0 - cdf.atom),  # P(S > 0) = 1 - prod pi_j (exato)
        }
    except AggregateCDFIntractable:
        m = len(calc.constraints)
        dists = [c.build_distribution(xv)[0] for c in calc.constraints]
        per_constraint = {
            eps: [max(0.0, float(d.quantile(1.0 - eps / m))) for d in dists]
            for eps in EPSILONS
        }
        quantiles = {eps: float(sum(per_constraint[eps])) for eps in EPSILONS}
        out = {
            "method": "per_constraint_bonferroni",
            "per_constraint_quantiles": {
                str(eps): per_constraint[eps] for eps in EPSILONS
            },
            # P(S>0) exato continua barato: 1 - prod P(Z_j <= 0), linear em m.
            "violation_prob": float(1.0 - np.prod([d.pi_at_zero() for d in dists])),
        }
    feasible = {eps: bool(quantiles[eps] <= 0.0) for eps in EPSILONS}
    out.update({
        "value": quantiles[0.05],            # (1-ε)-quantile of S at ε=0.05; lower = robust
        "quantiles": {str(eps): quantiles[eps] for eps in EPSILONS},
        "chance_feasible": {str(eps): feasible[eps] for eps in EPSILONS},
    })
    return out


def chance_sampled(problem: Problem, x: np.ndarray) -> Dict[str, Any]:
    """Cross-check Monte-Carlo do scorer exato (a implementacao pre-R4, preservada)."""
    S = aggregate_violations(problem, x)
    quantiles = {eps: float(np.quantile(S, 1.0 - eps)) for eps in EPSILONS}
    feasible = {eps: bool(quantiles[eps] <= 0.0) for eps in EPSILONS}
    return {
        "value": quantiles[0.05],
        "method": "sampled",
        "quantiles": {str(eps): quantiles[eps] for eps in EPSILONS},
        "chance_feasible": {str(eps): feasible[eps] for eps in EPSILONS},
        "violation_prob": float(np.mean(S > 0.0)),
    }


SCORER = register(Scorer(
    name="chance",
    higher_is_better=False,
    fn=chance,
    description="Chance-constraint (1-ε)-quantile of the aggregate violation (ε=0.05), exact "
                "via the closed-form F_S (per-constraint Bonferroni bound at scale); lower is "
                "more robust.",
))

SCORER_SAMPLED = register(Scorer(
    name="chance_sampled",
    higher_is_better=False,
    fn=chance_sampled,
    description="Monte-Carlo cross-check of the exact chance scorer (4000 scenarios, fixed "
                "seed); lower is more robust.",
))
