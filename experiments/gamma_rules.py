"""Γ-protection sob tres regras: a registrada, A e B (a que vale). So para informar o apendice.

Emenda de 2026-12-28 do ANALYSIS_PLAN.md: so limita o Γ do plano a linha que a incerteza consegue
violar (B). Aqui os MESMOS candidatos, cenarios e sementes do H4 sao pontuados pelas tres regras, para
mostrar quanto a correcao muda. Tambem conta os conjuntos em que um plano fortemente viavel fica
abaixo de um que pode falhar. Nenhuma decisao do estudo sai deste arquivo.

Run: python experiments/gamma_rules.py     (~3 min; so os candidatos gravados, sem solver)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem
from baselines.gamma_protection import gamma_protection
from experiments import _stats
from experiments.h1_divergence import MIN_CANDIDATES, grid_pools
from experiments.h4_head_to_head import GT_METRICS, GT_SEED_BASE, N_GT_SCENARIOS, _gt_pool_metrics
from experiments.sampler import EVAL_DISTS, dist_seed, sample_scenarios_dist
from experiments.solver import solver_name

RULES = ("registered", "A", "B")
OUT = Path(__file__).resolve().parent / "results"


def run(n_scenarios: int = N_GT_SCENARIOS) -> Dict[str, Any]:
    tau: Dict[str, Any] = {r: {g: {d: [] for d in EVAL_DISTS} for g in GT_METRICS} for r in RULES}
    nonranking, below = {r: 0 for r in RULES}, {r: 0 for r in RULES}
    n = 0
    for idx, inst in enumerate(grid_pools((0.05, 0.10, 0.20, 0.30), 30, 5, 4, 20260605, infeasible=True)):
        sols: List[List[float]] = inst["feasible"] + inst["infeasible"]
        if len(sols) < MIN_CANDIDATES:
            continue
        n += 1
        prob = Problem.from_schema(inst["problem"])
        gamma = {r: np.array([gamma_protection(prob, x, r)["value"] for x in sols]) for r in RULES}
        strong = np.array([(prob.violation_bounds(x)[1] <= 0.0).all() for x in sols])
        for r, g in gamma.items():
            nonranking[r] += _stats.is_constant(g)
            if strong.any() and not strong.all():
                below[r] += bool(g[strong].min() < g[~strong].max() - 1e-6)
        for d, kw in EVAL_DISTS.items():
            A, b = sample_scenarios_dist(prob, n_scenarios, dist_seed(GT_SEED_BASE + idx, d), **kw)
            for name, gt in zip(GT_METRICS, _gt_pool_metrics(prob, sols, A, b)):
                for r in RULES:
                    t = _stats.tau_b(gamma[r], -gt)
                    if t is not None:
                        tau[r][name][d].append(t)
    return {"n_pools": n, "n_scenarios": n_scenarios, "rules": {
        r: {"n_pools_cannot_rank": nonranking[r], "n_pools_strong_below_nonstrong": below[r],
            "median_tau_b": {g: {d: float(np.median(v)) for d, v in by.items()}
                             for g, by in tau[r].items()}} for r in RULES}}


if __name__ == "__main__":
    res = run()
    suffix = "" if solver_name() == "cbc" else f"_{solver_name()}"
    (OUT / f"gamma_rules{suffix}.json").write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=1))
