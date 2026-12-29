"""Os precos duais da microrrede sao derivadas de verdade? Confere sem usar o SLSQP.

O preco publicado e dc*/dtau_j = lambda_j * ghat_j. Basta que o plano otimo e os multiplicadores
sejam unicos para ele valer dos dois lados (apertar e afrouxar a meta); a condicao e suficiente, nao necessaria. Aqui o problema e refeito
por eliminacao: para cada solar x, a menor eolica w(x) que cumpre as metas (bissecao; a regiao
viavel em w e uma semirreta) e busca aurea no custo x + 1.1 w(x), convexo em x. Mede:
  - unicidade do plano: menor subida do custo ao afastar x de 0,1 MW do otimo;
  - unicidade dos multiplicadores: folga da linha inativa e menor valor singular (colunas
    normalizadas) dos gradientes ativos, incluindo o limite x >= 0;
  - derivadas a esquerda e a direita, por linha e com as duas metas juntas.

Run: python experiments/check_microgrid_prices.py      (~1 min, sem solver)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Dict, Sequence, Tuple

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments.case_microgrid import (_BACKBONE, _opt_ghat, _opt_grad_phi, _opt_phi, _opt_x4,
                                        microgrid_sizing_problem)

OUT = Path(__file__).resolve().parent / "results" / "check_microgrid_prices.json"
STEPS = (1e-3, 1e-4, 1e-5)
REL_TOL, ABS_TOL = 5e-3, 0.05
INST = microgrid_sizing_problem()
CONS, COST = INST["constraints"], INST["cost"][:2]
FIXED = float(INST["cost"][2:] @ _BACKBONE)
GOLD = (5 ** 0.5 - 1) / 2


def slack(j: int, x: float, w: float, tau: float) -> float:
    """(1-tau) ghat - phi; >= 0 equivale a eta_j >= tau. Com ghat <= 0 a linha esta protegida."""
    x4 = _opt_x4(np.array([x, w]))
    g = _opt_ghat(CONS[j], x4)
    return -g if g <= 0 else (1 - tau) * g - _opt_phi(CONS[j], x4)


def least_wind(x: float, taus: Sequence[float]) -> float:
    out = 0.0
    for j, tau in enumerate(taus):
        if slack(j, x, out, tau) >= 0:
            continue
        lo, hi = out, 200.0
        while hi - lo > 1e-13 * hi:
            mid = 0.5 * (lo + hi)
            if mid in (lo, hi):
                break
            lo, hi = (lo, mid) if slack(j, x, mid, tau) >= 0 else (mid, hi)
        out = hi
    return out


def cost_at(x: float, taus: Sequence[float]) -> float:
    return float(COST[0] * x + COST[1] * least_wind(x, taus)) + FIXED


def solve(taus: Sequence[float], a: float = 0.0, b: float = 120.0) -> Tuple[float, float]:
    """(solar otimo, custo otimo)."""
    lo, hi = a, b
    c, d = hi - GOLD * (hi - lo), lo + GOLD * (hi - lo)
    fc, fd = cost_at(c, taus), cost_at(d, taus)
    while hi - lo > 1e-6:
        if fc <= fd:
            hi, d, fd = d, c, fc
            c = hi - GOLD * (hi - lo)
            fc = cost_at(c, taus)
        else:
            lo, c, fc = c, d, fd
            d = lo + GOLD * (hi - lo)
            fd = cost_at(d, taus)
    best = min((cost_at(v, taus), v) for v in (a, 0.5 * (lo + hi)))
    return best[1], best[0]


def check(tau: float, published: Sequence[float]) -> Dict[str, Any]:
    base = (tau, tau)
    x, c = solve(base)
    w = least_wind(x, base)
    z = np.array([x, w])
    rows = [slack(j, x, w, tau) for j in range(2)]
    g = [_opt_ghat(cj, _opt_x4(z)) for cj in CONS]
    active = [j for j in range(2) if g[j] > 0 and abs(rows[j]) < 1e-8]
    normals = [(1 - tau) * CONS[j].a_hi[:2] - _opt_grad_phi(CONS[j], z) for j in active]
    normals += [np.eye(2)[i] for i in range(2) if z[i] <= 1e-5]
    unit = np.column_stack([v / np.linalg.norm(v) for v in normals])
    mult = np.linalg.lstsq(np.column_stack(normals), COST, rcond=None)[0]
    rise = [cost_at(v, base) - c for v in (x - 0.1, x + 0.1) if v >= 0]
    near = (max(0.0, x - 2.0), x + 2.0)

    def one_sided(rows_moved: Sequence[int]) -> Dict[str, Any]:
        out = {}
        for h in STEPS:
            t = [[tau + s * h * (j in rows_moved) for j in range(2)] for s in (-1, 1)]
            out[f"{h:g}"] = [round((c - solve(t[0], *near)[1]) / h, 4),
                             round((solve(t[1], *near)[1] - c) / h, 4)]
        return out

    per_row = [one_sided([j]) for j in range(2)]
    fine = f"{STEPS[-1]:g}"
    ok = [all(abs(v - p) <= max(ABS_TOL, REL_TOL * abs(p)) for v in d[fine])
          for d, p in zip(per_row, published)]
    return dict(tau=tau, z=[round(float(v), 4) for v in z], cost=round(c, 6),
                eta=[round(1 - _opt_phi(cj, _opt_x4(z)) / gj, 6) if gj > 0 else 1.0
                     for cj, gj in zip(CONS, g)],
                active_rows=active, solar_at_zero=bool(z[0] <= 1e-5),
                cost_rise_at_0p1_mw=round(min(rise), 8),
                smallest_singular_value=round(float(np.linalg.svd(unit)[1].min()), 6),
                n_active_normals=len(normals),
                active_multipliers=[round(float(v), 6) for v in mult], published=list(published),
                left_right_per_row=per_row, left_right_both_rows=one_sided([0, 1]),
                published_confirmed=ok)


if __name__ == "__main__":
    opt = json.loads((OUT.parent / "case_microgrid.json").read_text())["optimization"]
    res = [check(t, p) for t, p in zip(opt["taus"], opt["prices_per_tau"])]
    OUT.write_text(json.dumps(dict(config=dict(steps=STEPS, rel_tol=REL_TOL, abs_tol=ABS_TOL),
                                   by_tau=res), indent=2) + "\n")
    for r, c in zip(res, opt["costs"]):
        print(json.dumps(r), "| publicado c* =", c)
