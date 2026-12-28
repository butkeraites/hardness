"""Precisao da forma fechada quando as larguras sao muito diferentes.

A soma alternada sobre subconjuntos cancelava em float e devolvia eta = 67. Os
valores de referencia aqui NAO usam essa soma:

* analitico: uma uniforme larga (largura W) mais K-1 estreitas (largura w), todas
  centradas. Enquanto |t| + (K-1)w/2 <= W/2 vale F(t) = 1/2 + t/W,
  int_0^T F = T/2 + T^2/(2W) e E[Z+] = W/8 + (K-1) w^2/(24 W); fora do suporte
  F e 0 ou 1 e int_0^T F = T - E[Z+] para T >= sup Z.
* Monte Carlo com semente fixa.
"""
import numpy as np
import pytest

from hardness_fechado import GeneralizedUniformSum, LPIntervalConstraint, OPUUHardness

SEED = 20261227
RATIOS = [1.0, 10.0, 1e2, 1e3, 1e4, 1e6]
KS = [1, 2, 4, 8, 12, 16, 20]


def centered(widths):
    w = np.asarray(widths, dtype=float)
    return GeneralizedUniformSum(l=-w / 2, r=w)


def mc(widths, n=400_000):
    w = np.asarray(widths, dtype=float)
    return (np.random.default_rng(SEED).random((n, w.size)) - 0.5) @ w


@pytest.mark.parametrize("K", KS)
@pytest.mark.parametrize("ratio", RATIOS[1:])
def test_one_wide_many_narrow_matches_analytic(K, ratio):
    W, w = 1.0, 1.0 / ratio
    if (K - 1) * w >= W / 2:
        pytest.skip("fora do regime analitico")
    widths = [W] + [w] * (K - 1)
    d = centered(widths)
    half = sum(widths) / 2
    EZp = W / 8 + (K - 1) * w * w / (24 * W)
    edge = W / 2 - (K - 1) * w / 2  # borda do regime linear
    for t in (-edge, -edge / 3, 0.0, edge / 3, edge):
        assert d.F(t) == pytest.approx(0.5 + t / W, abs=1e-12)
    for T in (edge / 3, edge):
        assert d.integral_F_0_T(T) == pytest.approx(T / 2 + T * T / (2 * W), abs=1e-12)
    # bordas e fora do suporte
    assert d.F(-half) == pytest.approx(0.0, abs=1e-12)
    assert d.F(-2 * half) == 0.0
    assert d.F(half) == pytest.approx(1.0, abs=1e-12)
    assert d.F(2 * half) == 1.0
    for T in (half, 3 * half):
        assert d.integral_F_0_T(T) == pytest.approx(T - EZp, abs=1e-12)
    assert d.quantile(0.75) == pytest.approx(W / 4, abs=1e-8)


@pytest.mark.parametrize("K", range(1, 21))
@pytest.mark.parametrize("ratio", [1.0, 1e2, 1e6])
def test_matches_simulation_inside_and_outside_support(K, ratio):
    widths = [1.0] + [1.0 / ratio] * (K - 1)
    d, Z = centered(widths), mc(widths, n=100_000)
    half = sum(widths) / 2
    for t in (-1.5 * half, -half, -0.3 * half, 0.0, 0.4 * half, half, 1.5 * half):
        assert d.F(t) == pytest.approx(float((Z <= t).mean()), abs=0.01)
    for T in (0.4 * half, half, 1.5 * half):
        assert d.integral_F_0_T(T) / T == pytest.approx(
            float(np.maximum(T - Z, 0).mean() - np.maximum(-Z, 0).mean()) / T, abs=0.02)


@pytest.mark.parametrize("narrow, n_narrow", [(0.001, 7), (0.01, 11), (0.01, 15), (1.0, 7)])
def test_reported_cases(narrow, n_narrow):
    widths = [1.0] + [narrow] * n_narrow
    T = sum(widths) / 2
    Z = mc(widths)
    sim = float(np.maximum(T - Z, 0).mean() - np.maximum(-Z, 0).mean()) / T
    assert centered(widths).integral_F_0_T(T) / T == pytest.approx(sim, abs=0.002)


def _constraint(widths, shift=0.0):
    w = np.asarray(widths, dtype=float)
    return LPIntervalConstraint(shift - w / 2, shift + w / 2, 0.0, 0.0)


@pytest.mark.parametrize("mode", ["weighted", "aggregated", "aggregated_fs"])
def test_modes_wide_ratio(mode):
    widths = [100.0] + [0.1] * 7
    half = sum(widths) / 2
    EZp = 100 / 8 + 7 * 0.01 / 2400
    res = OPUUHardness([_constraint(widths)]).hardness(np.ones(8), mode=mode)
    assert res["eta"] == pytest.approx(1 - EZp / half, abs=1e-12)


def test_two_constraints_fs_wide_ratio():
    widths = [[1.0] + [0.01] * 5, [1.0] + [0.001] * 5]
    cons = [_constraint(widths[0] + [0.0] * 6),
            LPIntervalConstraint(np.r_[np.zeros(6), -np.array(widths[1]) / 2],
                                 np.r_[np.zeros(6), np.array(widths[1]) / 2], 0.0, 0.0)]
    calc, x = OPUUHardness(cons), np.ones(12)
    EZp = [1 / 8 + 5 * w * w / 24 for w in (0.01, 0.001)]
    B = sum(sum(w) / 2 for w in widths)
    exact = 1 - sum(EZp) / B
    assert calc.hardness(x, mode="aggregated")["eta"] == pytest.approx(exact, abs=1e-12)
    assert calc.hardness(x, mode="aggregated_fs")["eta"] == pytest.approx(exact, abs=1e-12)
    cdf = calc.aggregate_cdf(x)
    S = sum(np.maximum(mc(w), 0) for w in [widths[0]])
    rng = np.random.default_rng(SEED + 1)
    S = S + np.maximum((rng.random((S.size, 6)) - 0.5) @ np.array(widths[1]), 0)
    for t in (0.0, 0.2, 0.5, 0.9, B):
        assert cdf.F(t) == pytest.approx(float((S <= t).mean()), abs=0.003)
    assert cdf.quantile(0.95) == pytest.approx(float(np.quantile(S, 0.95)), abs=0.003)


@pytest.mark.parametrize("seed", range(20))
def test_eta_is_in_unit_interval_without_clipping(seed):
    rng = np.random.default_rng(seed)
    n = int(rng.integers(2, 14))
    cons = []
    for _ in range(3):
        c = rng.uniform(-1, 1, n)
        h = 10.0 ** rng.uniform(-6, 0, n)
        cons.append(LPIntervalConstraint(c - h, c + h, 0.1, 0.1))
    x = rng.uniform(0, 3, n)
    for mode in ("weighted", "aggregated"):
        res = OPUUHardness(cons).hardness(x, mode=mode)
        assert 0.0 <= res["eta"] <= 1.0
        assert np.all((res["etas_per_constraint"] >= 0) & (res["etas_per_constraint"] <= 1))


@pytest.mark.parametrize("mode", ["weighted", "aggregated", "aggregated_fs"])
def test_service_wide_ratio(mode):
    fastapi_testclient = pytest.importorskip("fastapi.testclient")
    from hardness_service.app import app

    widths = [100.0] + [0.1] * 7
    body = {"lb_A": [[-w / 2 for w in widths]], "ub_A": [[w / 2 for w in widths]],
            "lb_b": [0.0], "ub_b": [0.0], "solutions": [{"x": [1.0] * 8}],
            "options": {"engine": "closed_form", "mode": mode}}
    with fastapi_testclient.TestClient(app) as client:
        job = client.post("/hardness", json=body).json()
        got = client.get(f"/jobs/{job['job_id']}").json()
    assert got["status"] == "succeeded", got
    assert got["result"]["results"][0]["eta"] == pytest.approx(
        1 - (12.5 + 0.07 / 2400) / 50.35, abs=1e-12)


def test_fs_single_constraint_with_many_terms():
    widths = [100.0] + [0.1] * 19
    calc = OPUUHardness([_constraint(widths)])
    cdf = calc.aggregate_cdf(np.ones(20))
    half = sum(widths) / 2
    EZp = 100 / 8 + 19 * 0.01 / 2400
    assert cdf.F(10.0) == pytest.approx(0.6, abs=1e-12)
    assert cdf.integral_0_to(cdf.B) / cdf.B == pytest.approx(1 - EZp / half, abs=1e-12)
    assert cdf.quantile(0.95) == pytest.approx(45.0, abs=1e-6)


def test_quantile_terminates_on_narrow_support_far_from_zero():
    # o intervalo de bissecao chega a floats vizinhos antes da tolerancia pedida
    d = GeneralizedUniformSum(l=[1e9], r=[1e-3])
    assert d.quantile(0.5) == pytest.approx(1e9 + 5e-4, abs=1e-6)


def test_non_finite_input_is_rejected():
    with pytest.raises(ValueError):
        GeneralizedUniformSum(l=[0.0], r=[np.inf])
