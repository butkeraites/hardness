"""A correcao do raio de 2026-12-28 muda algum plano da grade ou da microrrede? Contagem.

`baselines/rrf.py` dava raio 0 a um plano com qualquer linha justa no valor nominal, mesmo sem
incerteza (emenda do ANALYSIS_PLAN.md). Aqui, para todo plano que entra no H1, nos conjuntos mistos
e na microrrede: quantos tem uma linha dessas, em quantos o raio de hoje difere do anterior, e a
maior diferenca. Nas rotas so parte dos raios muda: a rota com uma linha justa que tem incerteza
continua com raio 0. Esse recalculo esta em `case_cvrp.py`.

Run: python experiments/check_radius_rows.py     (sem solver)
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from typing import Any, Dict

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import REGISTRY, Problem
from experiments import case_microgrid, case_microgrid_sites
from experiments.h1_divergence import MIN_CANDIDATES, SENSITIVITY_GRIDS, grid_pools

OUT = Path(__file__).resolve().parent / "results" / "check_radius_rows.json"


def radius_before(prob: Problem, x) -> float:
    """A regra anterior a 2026-12-28: raio 0 com qualquer linha justa, mesmo sem incerteza."""
    mu = prob.nominal_violation(x)
    half = 0.5 * ((prob.ub_A - prob.lb_A) @ np.abs(x) + prob.ub_b - prob.lb_b)
    if np.any(mu >= 0.0):
        return 0.0
    return float(np.min(np.divide(-mu, half, out=np.full_like(mu, np.inf), where=half > 0.0)))


def count(plans) -> Dict[str, Any]:
    out = dict(n_plans=0, n_with_tight_certain_row=0, n_radius_changed=0, max_change=0.0)
    for prob, x in plans:
        x = np.asarray(x, dtype=float)
        half = 0.5 * ((prob.ub_A - prob.lb_A) @ np.abs(x) + prob.ub_b - prob.lb_b)
        out["n_plans"] += 1
        out["n_with_tight_certain_row"] += bool(np.any((prob.nominal_violation(x) == 0.0)
                                                       & (half <= prob.row_tol(x))))
        a, b = REGISTRY["rrf"].score(prob, x)["value"], radius_before(prob, x)
        change = 0.0 if a == b else abs(a - b)
        out["n_radius_changed"] += change > 1e-6 * max(1.0, abs(b))
        out["max_change"] = max(out["max_change"], change)
    return out


def grid_plans(widths, per_cell, n, m, seed, infeasible=False):
    for r in grid_pools(widths, per_cell, n, m, seed, infeasible=infeasible):
        xs = r["feasible"] + r.get("infeasible", [])
        if len(xs) >= MIN_CANDIDATES:
            prob = Problem.from_schema(r["problem"])
            yield from ((prob, x) for x in xs)


def microgrid_plans(run):
    """Todo plano que ``run`` pontua com o raio, na ordem em que o estudo os pontua."""
    seen, scorer = [], REGISTRY["rrf"]
    REGISTRY["rrf"] = type(scorer)(scorer.name, scorer.higher_is_better,
                                   lambda p, x: (seen.append((p, np.array(x))), scorer.fn(p, x))[1],
                                   scorer.description)
    try:
        run()
    finally:
        REGISTRY["rrf"] = scorer
    return seen


def run() -> Dict[str, Any]:
    res: Dict[str, Any] = {}
    before = os.environ.get("HARDNESS_SOLVER")
    try:
        for solver in ("cbc", "highs"):
            os.environ["HARDNESS_SOLVER"] = solver
            res[f"h1_{solver}"] = count(grid_plans((0.05, 0.20), 30, 5, 4, 20260605))
            res[f"h1_sizes_{solver}"] = count(
                p for seed, n, m in SENSITIVITY_GRIDS for p in grid_plans((0.05, 0.20), 15, n, m, seed))
            res[f"mixed_{solver}"] = count(grid_plans((0.05, 0.10, 0.20, 0.30), 30, 5, 4, 20260605, True))
    finally:
        os.environ.pop("HARDNESS_SOLVER") if before is None else os.environ.update(HARDNESS_SOLVER=before)
    res["microgrid_sites"] = count(microgrid_plans(case_microgrid_sites.run))
    res["microgrid_example"] = count(microgrid_plans(case_microgrid.run))
    return res


if __name__ == "__main__":
    result = run()
    OUT.write_text(json.dumps(result, indent=1) + "\n")
    print(json.dumps(result, indent=1))
