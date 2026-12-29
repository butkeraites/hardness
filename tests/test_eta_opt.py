"""Gate do harness de otimizacao sobre hardness (E9-S13).

Tres garantias, na linha de ``test_tables.py``:
1. os blocos T1-T6 do artefato commitado ``results/eta_opt.json`` passaram;
2. a tabela ``tables/tab_eta_opt.tex`` regenera do artefato (via make_tables --check,
   ja coberto por test_tables; aqui afirmamos que ela existe e e consumida);
3. os numeros citados na prosa da secao "Optimization over hardness" batem com o
   artefato — a classe de falha tabela/texto-divergente das rodadas R1/R2.

Skipped se o artefato nao existe (checkout sem a campanha).
"""
from pathlib import Path

import json

import pytest

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "experiments" / "results" / "eta_opt.json"
SECTION = ROOT / "docs" / "Study_of_hardness" / "sections" / "optimization_over_hardness.tex"
TABLE = ROOT / "docs" / "Study_of_hardness" / "tables" / "tab_eta_opt.tex"

pytestmark = pytest.mark.skipif(not ARTIFACT.exists(),
                                reason="eta_opt artifact not present in this checkout")


def _res():
    return json.loads(ARTIFACT.read_text())


def test_all_blocks_pass():
    res = _res()
    failing = [k for k in ("T1", "T2", "T3", "T4", "T5", "T6", "T7")
               if k in res and not res[k]["pass"]]
    assert res["all_pass"] and not failing, f"failing harness blocks: {failing}"


def test_table_emitted_and_consumed():
    assert TABLE.exists(), "tables/tab_eta_opt.tex missing; run experiments/make_tables.py"
    main_tex = (ROOT / "docs" / "Study_of_hardness" / "main.tex").read_text()
    section = SECTION.read_text() if SECTION.exists() else ""
    assert r"\input{tables/tab_eta_opt}" in main_tex + section, (
        "tab_eta_opt emitted but never \\input by the manuscript")


def test_section_quotes_match_artifact():
    """Toda quantidade citada na prosa da secao regenera do artefato."""
    assert SECTION.exists(), "section file missing"
    text = SECTION.read_text()
    res = _res()
    t3, t4, t5 = res["T3"], res["T4"], res["T5"]

    def money(v: float) -> str:
        return f"{v:,.0f}".replace(",", "{,}")

    # custo Soyster e gap na cauda da curva
    assert money(t3["soyster_cost"]) in text, "Soyster cost in prose diverges from artifact"
    gap_pct = f"{t3['gap_at_tau_max'] * 100:.2f}"
    assert gap_pct in text, f"tail gap {gap_pct}% not quoted as in artifact"

    # maximin sob orcamento apertado
    tau_star = f"{t4['tau_star_tight']:.3f}"
    assert tau_star in text, f"maximin tau*={tau_star} not quoted as in artifact"
    budget_pct = f"{round((1 - t4['budget_tight_factor']) * 100):d}"
    assert (budget_pct + r"\%") in text, "tight-budget percentage diverges from artifact"

    # razoes de criticalidade: spread interior
    spread_pct = f"{t5['interior_spread'] * 100:.2f}"
    assert spread_pct in text, f"interior KKT spread {spread_pct}% not quoted as in artifact"

    # eta_DR: curva RC_DR citada na subsecao (T7)
    if "T7" in res:
        for cost in res["T7"]["rc_dr_costs"]:
            assert money(cost) in text, (
                f"RC_DR cost {money(cost)} in prose diverges from artifact")


# ------------------------------------------------------------ errata de 27/12/2026
def _eta_opt():
    pytest.importorskip("scipy")
    import sys
    sys.path.insert(0, str(ROOT / "experiments"))
    import eta_opt
    return eta_opt


@pytest.mark.parametrize("k", [0, 20, 40, 42, 52, 53, 54, 60])
def test_eta_dr_is_scale_free(k):
    """Z ~ U[0, 2^-k], kappa = 2: eta_DR = 1/4 em qualquer escala (Prop. de invariancia)."""
    import numpy as np
    eo = _eta_opt()
    c = eo.LPIntervalConstraint(np.array([0.0]), np.array([2.0 ** -k]), 0.0, 0.0)
    assert eo.eta_dr(c, np.array([1.0]), 2.0) == pytest.approx(0.25, abs=1e-9)


class _FakeSolution:
    success, status, message, fun = False, 8, "falha simulada", 0.0

    def __init__(self, x):
        self.x = x


def test_failed_solver_is_not_reported_as_a_result(monkeypatch):
    """Um SLSQP que falha nao pode virar custo otimo nem veredito de inviabilidade."""
    import numpy as np
    eo = _eta_opt()
    monkeypatch.setattr(eo, "minimize", lambda f, x0, **kw: _FakeSolution(np.asarray(x0)))
    x_soy, cost_soy = eo.solve_soyster()
    with pytest.raises(RuntimeError):
        eo.solve_rc_tau(0.9, x_soy)
    with pytest.raises(RuntimeError):
        eo.block_t5()
    with pytest.raises(RuntimeError):
        eo.solve_rc_dr(0.9, x_soy)
    # o custo Soyster e viavel para tau = 0.9: uma falha nao pode dizer "inviavel"
    assert eo._feasible(0.9, cost_soy)


def test_farmer_costs_match_the_reduced_formula():
    """Para tau >= 1/2 cada linha do fazendeiro equivale a render f = 1 + (1-tau)/kappa vezes
    o pior rendimento, e o custo otimo tem forma fechada (derivacao independente do SLSQP)."""
    def cost(tau, kappa=1.0):
        f = 1.0 + (1.0 - tau) / kappa
        return 135500 / f if f >= 23 / 20 else 3250 / f + 404800 - 252000 * f
    res = _res()
    for tau, c in zip(res["T3"]["taus"], res["T3"]["costs"]):
        assert c == pytest.approx(cost(tau), rel=1e-6)
    for tau, c in zip(res["T7"]["dr_taus"], res["T7"]["rc_dr_costs"]):
        assert c == pytest.approx(cost(tau, res["T7"]["kappa"]), rel=1e-6)
    # maximin: cost(tau*) = 93% do custo Soyster
    assert cost(res["T4"]["tau_star_tight"]) == pytest.approx(0.93 * 156050, rel=1e-5)


def test_linear_certificate_agrees_with_the_engine():
    """A linha linear do certificado e eta_DR >= tau sao o mesmo conjunto (C1, nos dois ramos)."""
    import numpy as np
    eo = _eta_opt()
    seen = set()
    for x1 in np.linspace(1.0, 130.0, 44):
        for kappa in (1.0, 3.0):
            for tau in (0.2, 0.5, 0.9):
                x = np.array([x1, 7.0, 0.0, 0.0, 0.0])
                a, b = eo._linear_row(eo.C1, tau, kappa)
                slack = float(b) - sum(float(ai) * xi for ai, xi in zip(a, x))
                if abs(slack) > 1e-6:
                    inside = eo.eta_dr(eo.C1, x, kappa) >= tau
                    assert inside == (slack > 0)
                    seen.add(inside)
    assert seen == {True, False}


# ------------------------------------------- segunda errata (revisao independente)
def test_eta_dr_controls_the_error_on_the_brittleness_scale():
    """O erro da cauda e medido em beta, nao no suporte nem em q*.

    Z = 2^-30 - U, kappa = 2^31: a pior massa 1/kappa e U[2^-31, 2^-30], eta_DR = 1/4.
    Z = U + V, kappa = 2^31: eta_DR = sqrt(2/kappa)/3 = 2^-15/3."""
    import numpy as np
    eo = _eta_opt()
    b, kappa = 2.0 ** -30, 2.0 ** 31
    thin = eo.LPIntervalConstraint(np.array([-1.0]), np.array([0.0]), -b, -b)
    assert eo.eta_dr(thin, np.array([1.0]), kappa) == pytest.approx(0.25, abs=1e-9)
    assert eo.phi_kappa(thin, np.array([1.0]), kappa) == pytest.approx(0.75 * b, rel=1e-9)
    two = eo.LPIntervalConstraint(np.zeros(2), np.ones(2), 0.0, 0.0)
    assert eo.eta_dr(two, np.ones(2), kappa) == pytest.approx(2.0 ** -15 / 3, abs=1e-9)


@pytest.mark.parametrize("w", [1.0, 2.0 ** -20, 2.0 ** -40, 2.0 ** -60])
def test_eta_dr_survives_very_different_widths(w):
    """Z = U + wV: E[Z] = (1 + w)/2 e beta = 1 + w, logo eta = 1/2 para todo w."""
    import numpy as np
    eo = _eta_opt()
    c = eo.LPIntervalConstraint(np.zeros(2), np.array([1.0, w]), 0.0, 0.0)
    assert eo.eta_dr(c, np.ones(2), 1.0) == pytest.approx(0.5, abs=1e-12)


def test_eta_dr_of_a_certain_row_is_zero():
    """Z = 1 sem termo incerto: a CDF e um degrau, sem raiz F = 1 - 1/kappa."""
    import numpy as np
    eo = _eta_opt()
    c = eo.LPIntervalConstraint(np.array([1.0]), np.array([1.0]), 0.0, 0.0)
    assert eo.eta_dr(c, np.array([1.0]), 2.0) == 0.0


def _farmer_cost(tau, kappa=1):
    """Custo exato de RC_DR(tau), tau >= 1/2 (derivado a mao, sem o LP)."""
    from fractions import Fraction as Fr
    f = 1 + (1 - Fr(tau)) / Fr(kappa)
    return 135500 / f if f >= Fr(23, 20) else 3250 / f + 404800 - 252000 * f


@pytest.mark.parametrize("tau", [0.5, 0.625, 0.75, 0.84375, 0.875, 0.9375, 0.96875,
                                 0.984375, 0.9921875, 0.998046875, 0.9999990463256836, 1.0])
def test_boundary_budgets_are_decided_exactly(tau):
    """O maior float abaixo do custo exato e inviavel; o menor float a partir dele e viavel."""
    import math
    from fractions import Fraction as Fr
    eo = _eta_opt()
    c = _farmer_cost(tau)
    below = float(c)
    while Fr(below) >= c:
        below = math.nextafter(below, 0.0)
    assert not eo._feasible(tau, below)
    assert eo._feasible(tau, math.nextafter(below, math.inf))


def test_reviewer_budget_below_the_exact_cost_is_infeasible():
    # custo exato de RC(1/2): 271000/3
    assert not _eta_opt()._feasible(0.5, 90333.33333332333)


def test_optimal_cost_at_a_point_outside_the_bounds_is_rejected(monkeypatch):
    """(5119/75, -1, 200/3, 0, 250) custa 271000/3 e cumpre todas as linhas, mas y1 < 0."""
    import numpy as np
    eo = _eta_opt()
    x = np.array([5119 / 75, -1.0, 200 / 3, 0.0, 250.0])
    fake = _FakeSolution(x)
    fake.success, fake.status, fake.fun = True, 0, float(eo.COST @ x)
    assert fake.fun == pytest.approx(271000 / 3, abs=1e-6)
    monkeypatch.setattr(eo, "minimize", lambda *a, **kw: fake)
    with pytest.raises(RuntimeError):
        eo.solve_rc_tau(0.5, x)


def test_solver_check_is_on_the_hardness_scale():
    """Z = eps U em x = 1: eta = 1/2 e meta 3/4. O residuo na unidade da linha e eps/4 = 1e-6;
    o erro em eta e 1/4."""
    import numpy as np
    eo = _eta_opt()
    c = eo.LPIntervalConstraint(np.array([0.0]), np.array([4e-6]), 0.0, 0.0)
    fake = _FakeSolution(np.array([1.0]))
    fake.success, fake.fun = True, 1.0
    with pytest.raises(RuntimeError):
        eo._solved(fake, "teste", lambda x: x[0], [(0, 1)],
                   [(lambda x: eo.eta_dr(c, x, 1.0) - 0.75, eo.ETA_TOL)])
    # ponto que cumpre a meta passa; custo declarado diferente do custo em x, nao
    ok = [(lambda x: eo.eta_dr(c, x, 1.0) - 0.5, eo.ETA_TOL)]
    assert eo._solved(fake, "teste", lambda x: x[0], [(0, 1)], ok) is fake
    with pytest.raises(RuntimeError):
        eo._solved(fake, "teste", lambda x: 2 * x[0], [(0, 1)], ok)


def test_exact_lp_against_vertex_enumeration():
    """O simplex dual em fracoes contra a forca bruta nos vertices, inclusive casos vazios."""
    from fractions import Fraction as Fr
    from itertools import product
    eo = _eta_opt()
    empty = 0
    for a, b, c, d, e in product((-2, -1, 1), (-1, 2), (-3, 1), (-3, 0), (-2, 3)):
        rows = [([Fr(a), Fr(b)], Fr(d)), ([Fr(c), Fr(1)], Fr(e)), ([Fr(1), Fr(1)], Fr(4))]
        lines = rows + [([Fr(-1), Fr(0)], Fr(0)), ([Fr(0), Fr(-1)], Fr(0))]
        best = None
        for i in range(5):
            for j in range(i):
                (p, r), (q, s) = lines[i], lines[j]
                det = p[0] * q[1] - p[1] * q[0]
                if det == 0:
                    continue
                v = ((r * q[1] - p[1] * s) / det, (p[0] * s - r * q[0]) / det)
                if all(h[0] * v[0] + h[1] * v[1] <= k for h, k in lines):
                    val = v[0] + 3 * v[1]
                    best = val if best is None else min(best, val)
        got = eo._exact_lp([Fr(1), Fr(3)], rows)
        empty += best is None
        assert (None if got is None else got[1]) == best
    assert empty


# ------------------------------------------- terceira errata (segunda revisao)
@pytest.mark.parametrize("j", [25, 30, 45, 46, 47, 48, 49, 60])
def test_cvar_is_not_rebuilt_from_the_rounded_score(j):
    """Z = g - b, b ~ U[0, g^2], kappa = 2: P(Z>0) = 1/g e CVaR = 2 E[Z^+] = 1, com eta -> 1."""
    import numpy as np
    eo = _eta_opt()
    g = 2.0 ** 60 if j == 60 else 3.0 * 2.0 ** j
    c = eo.LPIntervalConstraint(np.array([g]), np.array([g]), 0.0, g * g)
    assert eo.phi_kappa(c, np.ones(1), 2.0) == pytest.approx(1.0, rel=1e-12)
    # kappa = 1: a mesma media sem o fator 2
    assert eo.phi_kappa(c, np.ones(1), 1.0) == pytest.approx(0.5, rel=1e-12)


def test_cvar_survives_cancelling_certain_terms():
    # Z = 2^53 + 1 - 2^53 - U = 1 - U; kappa = 2: media de U[1/2, 1] = 3/4
    import numpy as np
    eo = _eta_opt()
    a = np.array([2.0 ** 53, 1.0, -2.0 ** 53])
    c = eo.LPIntervalConstraint(a, a, 0.0, 1.0)
    assert eo.phi_kappa(c, np.ones(3), 2.0) == 0.75
    assert eo.eta_dr(c, np.ones(3), 2.0) == 0.25


def test_linear_row_and_score_read_the_data_the_same_way():
    """x = 3, a em [0,09999999999999999; 0,1], b = 0,3, tau = 3/4: um aceitava, outro nao."""
    import numpy as np
    eo = _eta_opt()
    c = eo.LPIntervalConstraint(np.array([0.09999999999999999]), np.array([0.1]), 0.3, 0.3)
    a, b = eo._linear_row(c, 0.75)
    assert (3 * a[0] <= b) == (eo.eta_dr(c, np.array([3.0]), 1.0) >= 0.75)


def test_linear_row_and_score_agree_on_the_boundary():
    """Em fracoes: no ponto de fronteira e logo ao lado dele, LP e nota decidem igual."""
    from fractions import Fraction as Fr
    import math
    import numpy as np
    eo = _eta_opt()
    seen = {True: 0, False: 0}
    for lo, hi in ((0.1, 0.3), (0.09999999999999999, 0.1), (2.4, 3.6), (1.0, 1.0 + 2.0 ** -40),
                   (0.7, 0.7000000000000001)):
        for b in (0.3, 1.0, 1e-9, 2.0 ** -45):
            for tau in (0.2, 0.5, 0.75, 0.9, Fr(9, 10), 1.0):
                for kappa in (1.0, 1.5, 3.0, 2.0 ** 31):
                    c = eo.LPIntervalConstraint(np.array([lo]), np.array([hi]), b, b)
                    (a,), rhs = eo._linear_row(c, tau, kappa)
                    edge = rhs / a if a > 0 else Fr(10) ** 6    # a <= 0: toda margem serve
                    for x in (edge, edge * (1 - Fr(1, 2 ** 90)), edge * (1 + Fr(1, 2 ** 90)),
                              Fr(float(edge)), Fr(math.nextafter(float(edge), 0.0))):
                        eta = eo._dr_exact(c, [x], kappa)[2]
                        assert (a * x <= rhs) == (eta >= Fr(tau))
                        seen[a * x <= rhs] += 1
    assert min(seen.values()) > 400 and sum(seen.values()) == 5 * 4 * 6 * 4 * 5


def test_dr_sweep_with_known_answers():
    """Um termo, Z ~ U[g - r, g]: CVaR = kappa g^2/(2r) se kappa g <= r, senao g - r/(2 kappa).
    Dois termos iguais e kappa = 2 * 4^m: CVaR = g - (2/3) r / 2^m, se r/2^m <= g."""
    from fractions import Fraction as Fr
    import numpy as np
    eo = _eta_opt()
    kinds = set()

    def compare(c, n, kappa, g, phi):
        eta = 1 - phi / g if g > 0 else Fr(1)
        got_phi, got = eo.phi_kappa(c, np.ones(n), kappa), eo.eta_dr(c, np.ones(n), kappa)
        assert got_phi == pytest.approx(float(phi), rel=1e-12, abs=0.0)
        assert got == pytest.approx(float(eta), abs=1e-12)
        kinds.add(float(eta))

    for scale in (2.0 ** -300, 2.0 ** -40, 1.0, 2.0 ** 200):
        # g = 2^i r ou 3 * 2^i r: chance minima, cauda, probabilidade cheia, margem enorme
        for i, q in ((i, q) for i in (-200, -60, -30, -1, 0, 1, 30, 50) for q in (1.0, 3.0)):
            for m in (0, 1, 31, 60):
                r, g, kappa = scale, q * scale * 2.0 ** i, 2.0 ** m
                R, G, k = Fr(r), Fr(g), Fr(kappa)
                a_hi = np.array([r, g, -r])              # Z = rU + g - r, sem arredondar g - r
                c = eo.LPIntervalConstraint(np.array([0.0, g, -r]), a_hi, 0.0, 0.0)
                phi = k * G * G / (2 * R) if k * G <= R else G - R / (2 * k)
                compare(c, 3, kappa, G, phi)
                if 2.0 ** -m * r <= g:
                    c = eo.LPIntervalConstraint(np.array([0.0, 0.0, g, -r, -r]),
                                                np.array([r, r, g, -r, -r]), 0.0, 0.0)
                    compare(c, 5, 2.0 * 4.0 ** m, G, G - Fr(2, 3) * R / 2 ** m)
        one = np.array([scale])
        compare(eo.LPIntervalConstraint(one, one, 0.0, 0.0), 1, 2.0, Fr(scale), Fr(scale))
        compare(eo.LPIntervalConstraint(-one, one * 0, 0.0, 0.0), 1, 2.0, Fr(0), Fr(0))
    assert {0.0, 0.25, 0.5, 0.75, 1.0} <= kinds


# ------------------------------------------- quarta errata (terceira revisao)
@pytest.mark.parametrize("kappa", [1.0, 2.0])
@pytest.mark.parametrize("g", [4, 8, 16, 32])
def test_plan_is_read_like_the_coefficients(g, kappa):
    """S 0,1 e -0,1 S se cancelam: Z = g - b, b ~ U[0, g^2], E[Z^+] = 1/2 e CVaR = kappa/2."""
    import numpy as np
    eo = _eta_opt()
    S = 5.0 * 2.0 ** 55 * g
    a = np.array([S, -0.1, float(g)])
    c = eo.LPIntervalConstraint(a, a, 0.0, float(g * g))
    x = np.array([0.1, S, 1.0])
    assert eo.phi_kappa(c, x, kappa) == kappa / 2
    assert eo.eta_dr(c, x, kappa) == 1 - kappa / (2 * g)


def test_plan_equal_to_the_right_hand_side_is_tight():
    import numpy as np
    eo = _eta_opt()
    for v in (0.1, 0.4, 0.9):                       # a = 1, x = b: Z = 0
        c = eo.LPIntervalConstraint(np.ones(1), np.ones(1), v, v)
        assert (eo.eta_dr(c, np.array([v]), 1.0), eo.phi_kappa(c, np.array([v]), 1.0)) == (1.0, 0.0)


@pytest.mark.parametrize("j", [53, 55])
@pytest.mark.parametrize("kind", ["int64", "int", "Fraction"])
def test_large_integers_keep_their_last_unit(j, kind):
    """a = (U, 1), b = B = 2^j, x = (1, B + 1): Z = 1 + U, eta = 1/4; em float, B + 1 vira B."""
    from fractions import Fraction as Fr
    import numpy as np
    eo = _eta_opt()
    B = 2 ** j
    x = {"int64": np.array([1, B + 1], dtype=np.int64), "int": [1, B + 1],
         "Fraction": [Fr(1), Fr(B + 1)]}[kind]
    c = eo.LPIntervalConstraint(np.array([0, 1]), np.array([1, 1]), B, B)
    row, rhs = eo._linear_row(c, 0.5)
    assert sum(p * int(v) for p, v in zip(row, x)) - rhs == 1       # o LP recusa
    assert (eo.eta_dr(c, x, 1.0), eo.phi_kappa(c, x, 1.0)) == (0.25, 1.5)
    # a unidade a mais tambem nao se perde em b: com b = B + 1, Z = U e o LP aceita
    b = B + 1 if kind == "int" else np.int64(B + 1)
    c = eo.LPIntervalConstraint(np.array([0, 1]), np.array([1, 1]), b, b)
    row, rhs = eo._linear_row(c, 0.5)
    assert rhs == B + 1 and sum(p * int(v) for p, v in zip(row, x)) == rhs
    assert eo.eta_dr(c, x, 1.0) == 0.5
