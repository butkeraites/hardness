"""Tolerancia unica (baselines/tolerance.py): linhas justas, empates e regra do H1."""
import math

import numpy as np
import pytest

from baselines import Problem, score
from baselines.tolerance import SOLVER_TOL, tie_ranks, top_set


def _tight(eps: float) -> tuple[Problem, list[float]]:
    """Uma linha x <= 10 nominalmente justa, com ``eps`` de excesso deixado pelo solver."""
    p = Problem(lb_A=np.array([[0.9]]), ub_A=np.array([[1.1]]), lb_b=np.array([10.0]),
                ub_b=np.array([10.0]))
    return p, [10.0 + eps]


@pytest.mark.parametrize("eps", [0.0, 1e-15, 1e-9, 1e-7])
def test_solver_residue_is_not_a_nominal_violation(eps):
    p, x = _tight(eps)
    assert score(p, x, ["nvdic"])["nvdic"]["value"] == 0.0
    assert p.nominal_violation(x)[0] == 0.0


def test_real_violation_survives_the_tolerance():
    p, x = _tight(1e-3)
    assert score(p, x, ["nvdic"])["nvdic"]["value"] > 0.0


def test_zero_tolerance_recovers_raw_floats():
    p, x = _tight(1e-9)
    p.tol = 0.0
    assert score(p, x, ["nvdic"])["nvdic"]["value"] > 0.0


def test_ties_are_relative_and_chain():
    assert tie_ranks([0.0, 0.5e-6, 1.0]).tolist() == [0, 0, 1]
    assert tie_ranks([1e6, 1e6 + 0.5, 2e6]).tolist() == [0, 0, 1]
    assert tie_ranks([0.0, 0.5e-6, 1.0], tol=0.0).tolist() == [0, 1, 2]
    assert top_set([1.0, 1.0 + 1e-9, 0.2]) == {0, 1}


def test_infinite_scores_do_not_tie_the_finite_ones():
    # RRF = +inf quando nada e incerto: nao pode inflar a escala e empatar o resto
    assert tie_ranks([1.0, math.inf, math.inf, 2.0, -math.inf]).tolist() == [1, 3, 3, 2, 0]
    assert tie_ranks([math.inf, math.inf]).tolist() == [0, 0]


def test_h1_rule_is_the_cell_sign_test_with_holm():
    """Emenda R1 do plano: teste de sinais por celula, Holm entre os seis comparadores. O topo da
    ordenacao e o IC nao entram na decisao; ficam a parte, como criterio anterior."""
    pytest.importorskip("scipy")
    from experiments.h1_divergence import EXTRA, TARGETS, decide

    def verdict(tau_of_cell, disjoint=lambda i: False):
        rows = [{"cell": str(i % 8), "eta_constant": False,
                 "tau": {t: tau_of_cell(i % 8) for t in TARGETS + EXTRA},
                 "disjoint": {t: disjoint(i) for t in TARGETS + EXTRA},
                 "not_identical": {t: True for t in TARGETS + EXTRA}} for i in range(40)]
        return decide(rows)["decisions"]["brittleness"]

    d = verdict(lambda c: 0.5)
    assert d["non_redundant"] and d["sign_test_p"] == 0.5 ** 8
    assert not d["earlier_criterion"]["supported"]                       # sem diferenca no topo
    assert verdict(lambda c: 0.5, lambda i: i % 5 == 0)["earlier_criterion"]["supported"]
    assert not verdict(lambda c: 0.5 if c < 4 else 1.0)["non_redundant"]  # 4 de 8 celulas
    # 7 de 8: p = 0,035 passa sozinho, mas nao com Holm entre seis
    assert not verdict(lambda c: 0.5 if c < 7 else 1.0)["non_redundant"]
    assert not verdict(lambda c: 0.99, lambda i: True)["non_redundant"]
    # a sensibilidade pedida pelo plano: 0,90 / 0,95 / 0,99
    assert verdict(lambda c: 0.93)["non_redundant_by_tau0"] == {"0.90": False, "0.95": True, "0.99": True}


def test_h1_reversals_use_the_thresholds_of_the_plan():
    """Mais de 1 % da amplitude de beta e mais de 0,01 em eta, as duas estritas."""
    pytest.importorskip("scipy")
    from experiments.h1_divergence import _best_reversal

    def rev(beta, eta):
        return _best_reversal(np.array(eta), -np.array(beta))

    assert rev([1.0, 1.005, 2.0], [0.5, 0.6, 0.4]) is None     # 0,5 % da amplitude
    assert rev([1.0, 1.5, 2.0], [0.5, 0.505, 0.4]) is None     # 0,005 em eta
    assert rev([1.0, 1.5, 2.0], [0.5, 0.6, 0.4])[1:] == (0, 1)


def test_eta_and_brittleness_share_the_top_when_a_plan_is_strongly_feasible():
    """Por que eta e brittleness nunca discordam do melhor plano nos conjuntos do H1."""
    rng = np.random.default_rng(0)
    for _ in range(20):
        lo = rng.uniform(0.0, 1.0, size=(3, 4))
        p = Problem(lb_A=lo, ub_A=lo + rng.uniform(0.0, 0.5, size=(3, 4)),
                    lb_b=np.full(3, 4.0), ub_b=np.full(3, 4.0))
        pool = [np.full(4, 0.1)] + [rng.uniform(0.0, 4.0, size=4) for _ in range(8)]
        r = [score(p, x, ["hardness_weighted", "brittleness"]) for x in pool]
        eta = [v["hardness_weighted"]["value"] for v in r]
        neg_beta = [-v["brittleness"]["value"] for v in r]
        # eta = 1 so com beta = 0, mas perto do canto E[Z+]/beta pode ficar abaixo da
        # tolerancia: o topo de eta contem o de brittleness, e os dois nunca sao disjuntos.
        assert top_set(neg_beta) <= top_set(eta)
