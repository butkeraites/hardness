"""Contraexemplos exatos que delimitam os enunciados do artigo (errata de 27/12/2026).

Cada teste refaz, em fracoes e sem o motor, um caso que derrubava ou limitava um enunciado
de ``main.tex`` ou ``sections/optimization_over_hardness.tex``. Servem para que uma edicao
futura nao devolva a versao forte demais do texto.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import factorial

import pytest


def law(L, widths):
    """(phi, beta, P(Z>0)) exatos de Z = L + soma U[0, r_k], por inclusao-exclusao."""
    L, r = Fr(L), [Fr(w) for w in widths if w]
    K, g = len(r), Fr(L) + sum(r)
    if g <= 0:
        return Fr(0), Fr(0), Fr(0)
    if K == 0:
        return g, g, Fr(1)
    R = Fr(1)
    for w in r:
        R *= w
    # sobrevivencia: -Z = -g + soma U[0, r_k]; E[Z^+] e P(Z>0) saem de (g - soma)_+
    phi = p = Fr(0)
    for n in range(K + 1):
        for J in combinations(r, n):
            h = g - sum(J)
            if h > 0:
                phi += (-1) ** n * h ** (K + 1)
                p += (-1) ** n * h ** K
    return phi / (factorial(K + 1) * R), g, p / (factorial(K) * R)


def eta(L, widths):
    phi, beta, _ = law(L, widths)
    return Fr(1) if beta == 0 else 1 - phi / beta


def test_law_against_elementary_cases():
    assert law(0, [1]) == (Fr(1, 2), 1, 1)
    assert law(-1, [1, 1]) == (Fr(1, 6), 1, Fr(1, 2))
    assert law(1, []) == (1, 1, 1)


def test_weighted_average_is_not_quasiconcave():
    # Z1 = x - U, Z2 = 2 - x - V, U, V ~ U[0, 1/2], pesos iguais
    def avg(x):
        h = Fr(1, 2)
        return (eta(x - h, [h]) + eta(2 - x - h, [h])) / 2
    assert [avg(Fr(x)) for x in (0, 1, 2)] == [Fr(9, 16), Fr(1, 4), Fr(9, 16)]


def test_kkt_needs_uncertainty_at_exactly_tight_rows():
    # min -x em [0, 2], Z1 = x - 1 certa, tau = 1/2: otimo x = 1 com eta = 1 (nao "ativa")
    grid = [Fr(k, 100) for k in range(201)]
    feas = [x for x in grid if eta(x - 1, []) >= Fr(1, 2)]
    assert max(feas) == 1 and eta(0, []) == 1
    # e o custo salta em tau = 0: a curva de preco nao e continua em geral
    assert max(x for x in grid if eta(x - 1, []) >= 0) == 2


def test_price_formula_has_a_kink_without_that_hypothesis():
    # acrescente Z2 = x - U[0, 2]: eta_2 = 1 - x/4; lambda_2 = 4, mas derivadas laterais 0 e 4
    for x in (Fr(1, 2), Fr(1), Fr(2)):
        assert eta(x - 2, [2]) == 1 - x / 4

    def cost(tau2):
        return -min(Fr(1), 4 * (1 - tau2))
    h, t = Fr(1, 1000), Fr(3, 4)
    assert (cost(t) - cost(t - h)) / h == 0 and (cost(t + h) - cost(t)) / h == 4


def test_conditional_row_limit_needs_width_in_the_limit():
    # Z = x a, a ~ U[0, 1], x -> 0: P(Z>0) = 1 sempre, logo E[a | Z>0] = 1/2, nao 1
    assert all(law(0, [Fr(1, n)])[2] == 1 for n in (1, 10, 1000))
    # com largura no limite: Z = a - (2 - e), a ~ U[1, 2]; P(Z>0) = e -> 0
    assert all(law(Fr(1, n) - 1, [1])[2] == Fr(1, n) for n in (2, 10, 1000))


def test_tightening_an_interval_can_hurt():
    # Z = 1 + r U[-1, 1]: phi = 1 para r <= 1, eta = r/(1+r) cresce com r
    for r in (Fr(1, 4), Fr(1, 2), Fr(1)):
        assert law(1 - r, [2 * r])[0] == 1 and eta(1 - r, [2 * r]) == r / (1 + r)


def test_exact_feasibility_can_isolate_an_irrational_point():
    # em z: Z1 = 1 - zU - (4z/3)V, Z2 = 3 - (4+z)U - (12(4-z)/7)V, tau = 15/16
    for z in (Fr(k, 64) for k in range(64, 129)):
        d = []
        for g, r, s in ((1, z, 4 * z / 3), (3, 4 + z, 12 * (4 - z) / 7)):
            phi, beta, _ = law(g - r - s, [r, s])
            d.append(phi / beta)
        assert d == [1 / (8 * z * z), Fr(7) / (8 * (16 - z * z))]
        assert max(d) > Fr(1, 16)                   # nenhum racional da grade serve
        assert (d[0] <= Fr(1, 16)) == (z * z >= 2) and (d[1] <= Fr(1, 16)) == (z * z <= 2)


def test_lower_limit_is_relative_to_the_worst_case():
    for n in (1, 10, 1000):
        assert eta(n, [1]) == Fr(1, 2 * n + 2)      # largura fixa, eta -> 0
        assert eta(0, [Fr(1, n)]) == Fr(1, 2)       # colapsa em beta, eta parado


def test_width_law_at_the_boundary():
    def z(mu, s):                                   # mu + s U[-1, 1]
        return (mu - s, [2 * s])

    def agg(s):
        laws = [law(*z(Fr(0), s)), law(*z(Fr(-1), s))]
        B = sum(v[1] for v in laws)
        return Fr(1) if B == 0 else 1 - sum(v[0] for v in laws) / B
    assert eta(*z(Fr(0), Fr(0))) == 1
    assert {eta(*z(Fr(0), Fr(s, 7))) for s in range(1, 20)} == {Fr(3, 4)}
    assert [agg(s) for s in (Fr(0), Fr(1), Fr(3, 2))] == [1, Fr(3, 4), Fr(19, 24)]


def test_almost_sure_violation_caps_hardness_at_one_half():
    for L in (Fr(0), Fr(1, 3), Fr(5)):
        for w in ([1], [1, 2], [Fr(1, 9), 3, 4]):
            assert law(L, w)[2] == 1 and eta(L, w) <= Fr(1, 2)
    # eta = 0.7 com um termo: P(Z>0) = 0.6
    assert eta(-Fr(2, 5), [1]) == Fr(7, 10) and law(-Fr(2, 5), [1])[2] == Fr(3, 5)


def test_term_family_multiplicity_and_count():
    # U + V: os dois nos em 1 contam duas vezes; como conjunto, F(2) = 3/2
    nodes = [(0, 1), (1, -1), (1, -1), (2, 1)]
    F2 = [sum(s * Fr(2 - a) ** 2 / 2 for a, s in fam) for fam in (nodes, set(nodes))]
    assert F2 == [1, Fr(3, 2)]
    # L = -1/2, larguras 1 e 2: 3 nos positivos + 2 monomios = 5 > 2^2, dentro de 2^K + K - 1
    taus = [Fr(-1, 2) + s for s in (0, 1, 2, 3)]
    signs = [1, -1, -1, 1]
    mono = [sum(s * (-t) ** (1 - d) for t, s in zip(taus, signs) if t <= 0) for d in (0, 1)]
    count = sum(t > 0 for t in taus) + sum(c != 0 for c in mono)
    assert count == 5 == 2 ** 2 + 2 - 1


def test_ratio_program_boundary_and_missing_minimum():
    # Z = x U[0, 1], x >= 1: razao 1/2 em todo x finito, logo t = 0 tambem e otimo
    assert {law(0, [x])[0] / law(0, [x])[1] for x in (1, 2, 50)} == {Fr(1, 2)}
    # Z = 1 - x U[0, 1]: razao 1/(2x) -> 0 sem minimo
    assert [law(1 - x, [x])[0] / law(1 - x, [x])[1] for x in (1, 5, 50)] == [
        Fr(1, 2), Fr(1, 10), Fr(1, 100)]


def test_dr_average_uses_a_separate_measure_per_row():
    # duas U[0, 1] independentes, kappa = 2. Por linha: media da metade superior = 3/4.
    separate = 1 - Fr(3, 4)
    # Conjunta: densidade 2 em {u + v >= 1}; E[u] = 2 int u * u du = 2/3
    joint = 1 - 2 * Fr(1, 3)
    assert (separate, joint) == (Fr(1, 4), Fr(1, 3)) and separate < joint


@pytest.mark.parametrize("c", [Fr(1), Fr(1, 2)])
def test_translation_changes_hardness(c):
    assert eta(0, [1]) == Fr(1, 2) and eta(c, [1]) == 1 - (c + Fr(1, 2)) / (c + 1)


def test_fixed_grid_integral_keeps_a_bias():
    # Z = 1: PI(alpha) = 1{alpha >= 1}; trapezio com M paineis devolve 1/(2M), nao 0
    for M in (10, 1000):
        vals = [1 if k == M else 0 for k in range(M + 1)]
        assert sum(Fr(a + b, 2 * M) for a, b in zip(vals, vals[1:])) == Fr(1, 2 * M)


# ---------------------------------------------- pontos da revisao independente
def test_prices_need_a_unique_plan():
    """min -x em [0,2]x[1,2], Z = x - 1 + yU, tau = 1/2: lambda = 2 unico, plano nao."""
    h = Fr(1, 2)

    def psi(x, y, tau, r=h):        # largura y(1/2 + r) - y(1/2 - r) = 2 y r, centro fixo
        phi, _, _ = law(x - 1 + y * (h - r), [2 * y * r])
        return phi - (1 - tau) * (x - 1 + y * (h + r))

    assert psi(h, Fr(1), h) < 0                                     # ponto estrito
    assert {psi(Fr(1), y, h) for y in (Fr(1), Fr(3, 2), Fr(2))} == {0}   # todo (1, y) e otimo
    # estacionaridade em (1, y): d psi/dx = P(Z>0) - (1 - tau) = 1/2, logo lambda = 2
    assert 1 / (law(0, [Fr(3, 2)])[2] - (1 - h)) == 2

    def best(tau, r=h):             # maior x com eta >= tau: x - 1 + y(1/2 + r) = k * 2 y r
        k = 2 * (1 - tau) if tau >= h else 1 / (2 * tau)
        xs = []
        for y in (Fr(1), Fr(2)):    # linear em y: o melhor esta numa ponta
            x = 1 - y * (h + r) + k * 2 * y * r
            assert psi(x, y, tau, r) == 0
            xs.append(x)
        return -max(xs)

    e = Fr(1, 10 ** 6)
    assert (best(h + e) - best(h)) / e == 2
    assert abs((best(h) - best(h - e)) / e - 4) < Fr(1, 10 ** 4)
    assert (best(h, h + e) - best(h, h)) / e == -2
    assert (best(h, h) - best(h, h - e)) / e == -1


def test_convexity_belongs_to_the_score_not_to_the_ratio():
    # razao E[Z+]/beta de xU + (1-x)V - 3/4: supernivel 1/8 contem as pontas e nao 15/16
    def ratio(x):
        return 1 - eta(-Fr(3, 4), [x, 1 - x])
    assert ratio(Fr(0)) == ratio(Fr(1)) == Fr(1, 8)
    assert ratio(Fr(15, 16)) == Fr(37, 360) < Fr(1, 8)


def test_zero_mean_violation_at_zero_brittleness_is_score_one():
    assert law(-1, [1])[:2] == (0, 0) and eta(-1, [1]) == 1
    assert law(-4, [1, 1, 1])[:2] == (0, 0)


def test_term_count_holds_only_after_collecting_by_degree():
    def counts(L, widths):
        K = len(widths)
        taus = [Fr(L) + sum(J) for n in range(K + 1) for J in combinations(widths, n)]
        pos = sum(t > 0 for t in taus)
        neg = len(taus) - pos
        return pos + K * neg, pos + (K if neg else 0), pos
    assert counts(Fr(-3, 2), [1, 2])[:2] == (6, 4)          # limite 2^2 + 2 - 1 = 5
    for K in range(1, 7):
        w = [2 ** i for i in range(K)]
        for L in range(-2 * sum(w) - 1, 2):
            assert counts(Fr(L, 2), w)[1] <= 2 ** K + K - 1
        assert counts(Fr(1, 2) - sum(w), w)[2] == 1         # beta = 1/2: um no positivo


def test_integral_formula_covers_certain_rows_but_the_cdf_formula_does_not():
    def pos(u):
        return max(u, Fr(0))
    for L in (Fr(-1), Fr(0), Fr(1, 2)):
        for T in (Fr(0), Fr(1, 4), Fr(2)):
            assert pos(T - L) - pos(-L) == max(Fr(0), T - max(L, Fr(0)))   # eq:intF, K = 0
    assert pos(Fr(-1)) ** 0 == 1                            # cdf em t < L: 1 em vez de 0


def test_row_unit_tolerance_does_not_control_hardness():
    for eps in (Fr(1), Fr(1, 10 ** 6)):
        phi, beta, _ = law(0, [eps])
        assert phi - (1 - Fr(3, 4)) * beta == eps / 4
        assert Fr(3, 4) - eta(0, [eps]) == Fr(1, 4)


def test_violation_probability_lower_bound():
    for L, w in ((Fr(-7, 10), [Fr(1)]), (Fr(1), [Fr(2)]), (Fr(-1), [1, 1]), (Fr(-2), [1, 2, 3]),
                 (Fr(1), []), (Fr(-3, 4), [Fr(15, 16), Fr(1, 16)])):
        low = min(Fr(1), 2 * (1 - eta(L, w)))
        assert law(L, w)[2] >= low
        if len(w) == 1:
            assert law(L, w)[2] == low                      # um termo: igualdade
    assert min(Fr(1), 2 * (1 - Fr(7, 10))) == Fr(3, 5)


def test_worked_numbers_are_approximate():
    def cost(t):
        f = 2 - t
        return 135500 / f if f >= Fr(23, 20) else 3250 / f + 404800 - 252000 * f
    steps = [cost(Fr(k + 1, 100)) - cost(Fr(k, 100)) for k in range(90, 100)]
    assert Fr(2547) < min(steps) and max(steps) < Fr(25522, 10)
    budget = Fr(93, 100) * 156050
    assert cost(Fr(957182316352504, 10 ** 15)) < budget < cost(Fr(957182316352505, 10 ** 15))


def test_sample_max_bias_order_for_one_uniform():
    """Z = U: dado o maximo M, os outros N - 1 pontos sao U[0, M]; E[media/M] = 1/2 + 1/(2N)."""
    for N in range(1, 50):
        mean_ratio = (1 + (N - 1) * Fr(1, 2)) / N
        assert (1 - mean_ratio) - eta(0, [Fr(1)]) == -Fr(1, 2 * N)
    # N = 1: media = maximo, estimativa 0 sempre; o valor certo e 1/2
    assert 1 - Fr(1) == 0 != eta(0, [Fr(1)])


def test_unbounded_plan_set_has_no_finite_left_derivative():
    """min -x em [0,oo)x[1,oo), Z = x - 1 + yU: valor -1 em tau = 1/2 e -oo abaixo."""
    half = Fr(1, 2)
    assert eta(half - 1, [Fr(1)]) > half                             # (1/2, 1) e estrito
    for y in (Fr(1), Fr(7), Fr(10 ** 6)):
        assert eta(0, [y]) == half                                   # todo (1, y) e viavel...
        assert eta(Fr(1, 10 ** 9), [y]) < half                       # ...e x > 1 nao e
        for tau in (Fr(1, 4), Fr(49, 100), half - Fr(1, 10 ** 9)):
            assert eta(y * (1 / (2 * tau) - 1), [y]) == tau          # x - 1 cresce com y


def test_prices_can_exist_without_a_unique_plan():
    """min -x em [0,2]x[1,2], Z = x - 2U, y livre: valor -4(1 - tau) em volta de 3/4."""
    for tau in (Fr(5, 8), Fr(3, 4), Fr(7, 8)):
        x = 4 * (1 - tau)
        assert 0 < x < 2 and eta(x - 2, [Fr(2)]) == tau
        assert eta(x + Fr(1, 10 ** 6) - 2, [Fr(2)]) < tau
