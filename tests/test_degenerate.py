"""Regressao do bug degenerado (achado da verificacao R5, E11-S20).

A versao anterior de ``build_distribution`` modelava restricoes totalmente
deterministicas (nenhum termo aleatorio em x) com um uniforme "de mentira" de
largura 1 E somava o offset em dobro: Z == c virava U[2c, 2c+1], produzindo
eta (e eta_DR) fora de [0,1] — eta_DR = -1.008 medido em C1 do fazendeiro em
x = (0, 100, 0, 0, 0). Estes testes fixam o comportamento exato da massa pontual.
"""
import numpy as np
import pytest

from hardness_fechado import (AggregateCDFIntractable, DegenerateViolation,
                              LPIntervalConstraint, OPUUHardness)

# C1 do fazendeiro: 200 - v1 x1 - y1 <= 0, v1 ~ U[2,3]; em x1 = 0 a linha e
# deterministica (y1 e b certos): Z == 200 - y1.
C1 = LPIntervalConstraint(np.array([-3.0, -1.0]), np.array([-2.0, -1.0]), -200.0, -200.0)


def test_point_mass_distribution_api():
    d, info = C1.build_distribution(np.array([0.0, 100.0]))  # Z == 100
    assert isinstance(d, DegenerateViolation)
    assert info["K"] == 0
    assert d.F(99.9) == 0.0 and d.F(100.0) == 1.0
    assert d.quantile(0.5) == 100.0
    assert d.pi_at_zero() == 0.0
    # E[Z^+] = beta - int_0^beta F = 100 - 0 = 100 (Z = beta q.c. => eta_j = 0)
    assert d.integral_F_0_T(100.0) == 0.0


def test_eta_in_unit_interval_on_degenerate_points():
    calc = OPUUHardness([C1], weights=np.array([1.0]))
    # violada com certeza: Z == 100 => eta = 0 (Z = beta q.c.)
    res = calc.hardness(np.array([0.0, 100.0]), mode="weighted")
    assert res["eta"] == pytest.approx(0.0, abs=1e-12)
    # fortemente viavel: Z == -50 => eta = 1
    res = calc.hardness(np.array([0.0, 250.0]), mode="weighted")
    assert res["eta"] == pytest.approx(1.0, abs=1e-12)
    # agregado linear da o mesmo nos dois casos
    assert calc.hardness(np.array([0.0, 100.0]), mode="aggregated")["eta"] == \
        pytest.approx(0.0, abs=1e-12)


def test_fs_path_refuses_degenerate_active_constraint():
    """A convolucao explicita de F_S assume pecas continuas: restricao ativa
    deterministica deve cair para o caminho por-restricao, nunca corromper."""
    calc = OPUUHardness([C1], weights=np.array([1.0]))
    with pytest.raises(AggregateCDFIntractable):
        calc.aggregate_cdf(np.array([0.0, 100.0]))
    # inativa (forte) nao atrapalha: F_S existe e e o atomo puro
    cdf = calc.aggregate_cdf(np.array([0.0, 250.0]))
    assert cdf.atom == pytest.approx(1.0)
