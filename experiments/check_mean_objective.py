"""A nota media pode servir de objetivo? Procura vales ao longo de segmentos.

A media ponderada das notas nao e quase-concava em geral (contraexemplo abaixo). Este roteiro
mede com que frequencia isso aparece nos conjuntos do H1: em cada instancia, ate 5 segmentos
entre candidatos, 41 pontos; um "vale" e um ponto abaixo do que ha dos dois lados por mais que
1e-6. O minimo das notas entra como controle (nao pode ter vale). Tambem reconfere, por grade
fina na reta do orcamento, os dois otimos de uma linha que o artigo cita (eta_opt.py, T5).

Run: python experiments/check_mean_objective.py      (~20 s, sem solver: usa os conjuntos em cache)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from baselines import Problem
from experiments import eta_opt
from experiments.h1_divergence import grid_pools
from hardness_fechado import LPIntervalConstraint, OPUUHardness

OUT = Path(__file__).resolve().parent / "results" / "check_mean_objective.json"
SEED, N_SEGMENTS, N_POINTS, TOL, N_GRID = 7, 5, 41, 1e-6, 4001


def valley(f) -> float:
    """Maior queda abaixo do menor dos dois maximos laterais (0 se f e quase-concava na malha)."""
    f = np.asarray(f, dtype=float)
    left, right = np.maximum.accumulate(f), np.maximum.accumulate(f[::-1])[::-1]
    return float((np.minimum(left, right) - f).max())


def curves(cons: List[LPIntervalConstraint], xs) -> Dict[str, List[float]]:
    calc = OPUUHardness(cons, weights=np.full(len(cons), 1.0 / len(cons)))
    out: Dict[str, List[float]] = {"mean": [], "aggregated": [], "min": []}
    for x in xs:
        r = calc.hardness(x, mode="weighted")
        out["mean"].append(float(r["eta"]))
        out["min"].append(float(min(r["etas_per_constraint"])))
        out["aggregated"].append(float(calc.hardness(x, mode="aggregated")["eta"]))
    return out


def counterexample() -> Dict[str, Any]:
    """Duas linhas, uma variavel: medias 13/24, 9/20, 13/20 em x = 0, 1, 2."""
    v = lambda a: np.array([a])
    cons = [LPIntervalConstraint(v(0.75), v(1.25), 0.0, 0.5),
            LPIntervalConstraint(v(-1.25), v(-0.75), -1.5, -1.25)]
    c = curves(cons, [v(0.0), v(1.0), v(2.0)])
    return dict(mean=c["mean"], valley_mean=valley(c["mean"]), valley_min=valley(c["min"]))


def segments() -> Dict[str, Any]:
    rng = np.random.default_rng(SEED)
    n = instances = 0
    hits: Dict[str, List[int]] = {"mean": [], "aggregated": [], "min": []}
    worst = dict.fromkeys(hits, 0.0)
    for i, row in enumerate(grid_pools((0.05, 0.2), 30, 5, 4, 20260605)):
        p, s = Problem.from_schema(row["problem"]), np.array(row["feasible"], dtype=float)
        if len(s) < 2:
            continue
        instances += 1
        cons = [LPIntervalConstraint(p.lb_A[j], p.ub_A[j], p.lb_b[j], p.ub_b[j])
                for j in range(p.lb_A.shape[0])]
        pairs = [(a, b) for a in range(len(s)) for b in range(a)]
        for q in rng.permutation(len(pairs))[:N_SEGMENTS]:
            u, w = s[pairs[q][0]], s[pairs[q][1]]
            n += 1
            for k, f in curves(cons, [u + (w - u) * t for t in np.linspace(0, 1, N_POINTS)]).items():
                d = valley(f)
                worst[k] = max(worst[k], d)
                if d > TOL:
                    hits[k].append(i)
    return dict(instances=instances, segments=n,
                **{k: dict(segments_with_valley=len(h), instances_with_valley=len(set(h)),
                           deepest=round(worst[k], 6)) for k, h in hits.items()})


def one_row_optima() -> Dict[str, Any]:
    """Grade na reta do orcamento, sem supor convexidade, contra o SLSQP publicado."""
    pub = json.loads((OUT.parent / "eta_opt.json").read_text())["T5"]
    two = lambda lo, hi, b: LPIntervalConstraint(np.array(lo), np.array(hi), b, b)
    cases = dict(corner=(two([-3.0, -1.0], [-2.0, -1.0], -200.0), (150.0, 238.0), 12_000.0),
                 interior=(two([-0.35, -0.40], [-0.10, -0.10], -10.0), (1.0, 1.1), 60.0))
    out = {}
    for name, (con, cost, budget) in cases.items():
        s = np.linspace(0.0, 1.0, N_GRID)
        xs = np.column_stack([s * budget / cost[0], (1 - s) * budget / cost[1]])
        eta = [eta_opt.eta_phi(con, x)[0] for x in xs]
        i = int(np.argmax(eta))
        out[name] = dict(grid_x=xs[i].round(4).tolist(), grid_eta=round(eta[i], 6),
                         published_x=pub[f"{name}_z"], published_eta=pub[f"{name}_eta"])
    return out


if __name__ == "__main__":
    res = dict(config=dict(seed=SEED, segments_per_instance=N_SEGMENTS, points=N_POINTS, tol=TOL),
               counterexample=counterexample(), segments=segments(), one_row_optima=one_row_optima())
    OUT.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
