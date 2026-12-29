"""Tolerancia numerica unica de todo o estudo (linhas justas e empates).

Os candidatos vem de um solver de PL/PLI, que so garante viabilidade ate a sua
tolerancia primal (CBC: 1e-6; HiGHS: 1e-7 em PL, 1e-6 em PLI). Um excesso menor que
isso e residuo do solver, nao violacao; e duas notas que diferem menos que isso sao
empate, nao ordem. Uma so constante, ``SOLVER_TOL``, governa os dois usos:

1. LINHA. ``a_j x - b_j`` conta como 0 quando seu modulo e <= tol * escala_j, com
   ``escala_j = max(1, |b_j|, sum_i |a_ji x_i|)`` (a atividade da linha: a tolerancia e
   relativa ao tamanho das parcelas somadas, porque x e lido com ~8 digitos).
   Implementado uma vez em ``Problem.snap``; todo scorer e todo oraculo Monte-Carlo
   le violacoes por ele.
2. EMPATE. Notas em um conjunto empatam quando diferem <= tol * max(1, max|nota|);
   grupos por encadeamento simples dos valores ordenados (sem fronteira de
   arredondamento). Todo tau, rho e "primeiro colocado" passa por ``tie_ranks`` /
   ``top_set``.

``tol = 0`` recupera a comparacao de floats crus (a versao anterior do estudo).
"""

from __future__ import annotations

from typing import Set

import numpy as np

SOLVER_TOL = 1e-6


def tie_ranks(values, tol: float = SOLVER_TOL) -> np.ndarray:
    """Posto denso (0 = menor), com valores a menos de ``tol`` (relativo) empatados."""
    v = np.asarray(values, dtype=float)
    if v.size == 0:
        return np.zeros(0, dtype=int)
    order = np.argsort(v, kind="stable")
    # A escala usa so notas finitas (o RRF vale +inf quando nada e incerto); infinitos do
    # mesmo sinal empatam entre si e ficam estritamente acima/abaixo dos finitos.
    finite = np.abs(v[np.isfinite(v)])
    scale = max(1.0, float(finite.max())) if finite.size else 1.0
    lo, hi = v[order][:-1], v[order][1:]
    step = np.zeros(lo.size, dtype=bool)
    differ = lo != hi
    step[differ] = hi[differ] - lo[differ] > tol * scale
    ranks = np.empty(v.size, dtype=int)
    ranks[order] = np.concatenate([[0], np.cumsum(step)])
    return ranks


def top_set(values, tol: float = SOLVER_TOL) -> Set[int]:
    """Indices empatados no maior valor."""
    r = tie_ranks(values, tol)
    return set(np.flatnonzero(r == r.max()).tolist()) if r.size else set()
