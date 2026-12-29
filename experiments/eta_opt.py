"""Verificacao numerica seeded da teoria de otimizacao sobre hardness (E9-S13).

Producao do prototipo R5 (``proto_eta_opt.py``): mesmos blocos T1-T6, agora com
artefato JSON (``results/eta_opt.json``) consumido por ``make_tables.py``
(``tables/tab_eta_opt.tex``) e gateado por ``tests/test_eta_opt.py`` — os numeros
citados na secao "Optimization over hardness" do paper regeneram daqui.

Blocos (cada afirmacao da secao e re-verificada, nao assumida):

  T1  phi_j(x) = E[Z_j^+] e convexa em x >= 0; gradiente exato
      grad phi = E[a 1{Z>0}]  (oraculo fechado = derivada da forma fechada).
  T2  superlevel sets {x : eta_j(x) >= tau} sao convexos (quase-concavidade,
      incluindo a colagem atraves da fronteira de viabilidade forte g_hat = 0).
  T3  contraparte tau-hardness RC(tau): min c.x s.a. eta_j >= tau interpola
      nominal -> Soyster; custo monotono em tau (curva preco-da-hardness).
  T4  maximin hardness via bissecao em tau (viabilidade decidida por LP exato).
  T5  condicao KKT de razao de criticalidade no maximo de eta sob orcamento:
      (E[a_i 1{Z>0}] - (1-eta) abar_i)/c_i igualadas (newsvendor generalizado);
      canto -> desigualdade, interior -> igualdade.
  T6  dual layer-cake: E[Z^+] = sup_{0<=w<=1} E[wZ], atingido em w*=1{Z>0};
      validade global dos cortes gerados pelo oraculo de separacao.
  T7  eta_DR (kappa-banda de densidade): phi^kappa = CVaR_{1-1/kappa}(Z^+) exato
      vs banda extremal MC; convexidade; sanduiche phi <= phi^kappa <= min(kappa phi,
      beta); limite kappa->1; lei do sinal de largura; RC_DR(tau) no fazendeiro.

Determinismo: os numeros-manchete (c*(tau), custo Soyster, tau* maximin) sao
deterministicos (otimo exato em fracoes, conferido por SLSQP, sem RNG); os diagnosticos Monte-Carlo
usam um Generator proprio por bloco (SEED+offset), entao a ordem dos blocos nao
afeta os draws. Valores gravados arredondados a RD decimais (estabilidade
cross-arch, ver REPRODUCE.md).

Run: python experiments/eta_opt.py        (exit 0 sse todos os blocos passam)
"""
from __future__ import annotations

import json
import math
import sys
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from hardness_fechado import LPIntervalConstraint, OPUUHardness  # noqa: E402

try:
    from scipy.optimize import linprog, minimize
except ImportError:  # pragma: no cover
    print("scipy ausente")
    sys.exit(1)

# ------------------------------------------------------------------- config
SEED = 20260611                      # registrado em REPRODUCE.md
RD = 6                               # arredondamento do artefato (cross-arch)
TAUS = (0.50, 0.90, 0.99, 0.999)     # grade da curva preco-da-hardness
BUDGET_LOOSE = 1.06                  # x custo Soyster -> tau* ~ 1 esperado
BUDGET_TIGHT = 0.93                  # x custo Soyster -> tau* interior
BISECT_ITERS = 20
GRAD_MC_N = 1_500_000
KKT_MC_N = 1_500_000
LAYERCAKE_MC_N = 2_000_000
RESULTS_DIR = Path(__file__).resolve().parent / "results"

# ---------------------------------------------------------------- instancia
# Fazendeiro (sec. do estudo de caso), forma <= 0; x = (x1, y1, x2, y2, x3) >= 0.
#   C1: 200 - v1 x1 - y1 <= 0, v1 ~ U[2,3]
#   C2: 240 - v2 x2 - y2 <= 0, v2 ~ U[2.4,3.6]
#   C3: 6000 - v3 x3    <= 0, v3 ~ U[16,24]
C1 = LPIntervalConstraint(np.array([-3.0, -1.0, 0, 0, 0]), np.array([-2.0, -1.0, 0, 0, 0]), -200.0, -200.0)
C2 = LPIntervalConstraint(np.array([0, 0, -3.6, -1.0, 0]), np.array([0, 0, -2.4, -1.0, 0]), -240.0, -240.0)
C3 = LPIntervalConstraint(np.array([0, 0, 0, 0, -24.0]), np.array([0, 0, 0, 0, -16.0]), -6000.0, -6000.0)
CONS = [C1, C2, C3]
COST = np.array([150.0, 238.0, 230.0, 210.0, 260.0])
LAND = np.array([1.0, 0.0, 1.0, 0.0, 1.0])  # x1+x2+x3 <= 500

FAILURES: list[str] = []


def check(name: str, ok: bool, detail: str = "") -> bool:
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILURES.append(name)
    return bool(ok)


def ghat(c: LPIntervalConstraint, x: np.ndarray) -> float:
    """Sup do violation nao truncado: sup_v Z = sum max(a_lo x, a_hi x) - b_lo."""
    return float(np.maximum(c.a_lo * x, c.a_hi * x).sum() - c.b_lo)


def eta_phi(c: LPIntervalConstraint, x: np.ndarray) -> tuple[float, float]:
    """(eta_j, phi_j = E[Z^+]) em ponto flutuante, pelo engine fechado (identidade
    media-violacao). phi_j perde precisao relativa com eta_j perto de 1; ``phi_kappa`` nao."""
    g = ghat(c, x)
    if g <= 0:
        return 1.0, 0.0
    h = OPUUHardness([c], weights=np.array([1.0])).hardness(np.asarray(x, float), mode="weighted")
    eta = float(h["eta"])
    return eta, g * (1.0 - eta)


def rc_slack(c: LPIntervalConstraint, x: np.ndarray, tau: float, phi: float | None = None) -> float:
    """Folga da meta eta_j >= tau: (1-tau) [ghat]^+ - phi, viavel se >= 0.

    A parte positiva e essencial: sem ela a linha exige ghat >= 0 e elimina os planos que
    nunca falham (ghat < 0, nota 1). Ver tests/test_never_failing_plans.py."""
    return (1 - tau) * max(ghat(c, x), 0.0) - (eta_phi(c, x)[1] if phi is None else phi)


def sample_Z(c: LPIntervalConstraint, x: np.ndarray, N: int, rng: np.random.Generator) -> np.ndarray:
    A = rng.uniform(c.a_lo, c.a_hi, size=(N, x.size))
    b = rng.uniform(min(c.b_lo, c.b_hi), max(c.b_lo, c.b_hi), size=N)
    return A @ x - b


# ------------------------------------------------------------------ T1
def block_t1() -> Dict[str, Any]:
    print("T1: convexidade de phi e oraculo de gradiente")
    rng = np.random.default_rng(SEED + 1)
    ok_cvx = True
    for _ in range(120):
        xa = rng.uniform(0, 400, size=5)
        xb = rng.uniform(0, 400, size=5)
        lam = rng.uniform()
        for c in CONS:
            pa, pb = eta_phi(c, xa)[1], eta_phi(c, xb)[1]
            pm = eta_phi(c, lam * xa + (1 - lam) * xb)[1]
            if pm > lam * pa + (1 - lam) * pb + 1e-7 * (1 + abs(pa) + abs(pb)):
                ok_cvx = False
    p1 = check("phi convexa (120 segmentos aleatorios x 3 restricoes)", ok_cvx)

    # gradiente: diferencas finitas da forma fechada vs MC de E[a 1{Z>0}]
    c, x0, h = C2, np.array([80.0, 10.0, 50.0, 30.0, 300.0]), 1e-4
    fd = np.zeros(5)
    for i in range(5):
        e = np.zeros(5)
        e[i] = h
        fd[i] = (eta_phi(c, x0 + e)[1] - eta_phi(c, x0 - e)[1]) / (2 * h)
    A = rng.uniform(c.a_lo, c.a_hi, size=(GRAD_MC_N, 5))
    Z = A @ x0 - np.full(GRAD_MC_N, -240.0)
    mc = (A * (Z > 0)[:, None]).mean(axis=0)
    err = float(np.abs(fd - mc).max())
    p2 = check("grad phi = E[a 1{Z>0}] (FD exato vs MC 1.5e6)", err < 8e-3, f"max err {err:.2e}")
    return {"pass": p1 and p2, "convexity_segments": 120, "grad_oracle_max_err": round(err, RD)}


# ------------------------------------------------------------------ T2
def block_t2() -> Dict[str, Any]:
    print("T2: convexidade dos superniveis {eta_j >= tau} (com colagem em g_hat=0)")
    rng = np.random.default_rng(SEED + 2)
    ok_lvl, worst, done = True, 0.0, 0
    while done < 500:
        cj = CONS[int(rng.integers(0, 3))]
        tau = rng.uniform(0.05, 0.98)
        pts, attempts = [], 0
        while len(pts) < 2 and attempts < 60:
            x = rng.uniform(0, 500, size=5)
            attempts += 1
            if eta_phi(cj, x)[0] >= tau:
                pts.append(x)
        if len(pts) < 2:
            continue
        lam = rng.uniform()
        em = eta_phi(cj, lam * pts[0] + (1 - lam) * pts[1])[0]
        worst = min(worst, em - tau)
        if em < tau - 1e-9:
            ok_lvl = False
        done += 1
    p1 = check("500 pares aleatorios: ponto medio permanece no supernivel", ok_lvl,
               f"pior folga {worst:.2e}")

    # colagem explicita: x_forte (g_hat<0) + x_exposto, atravessando a fronteira
    xs = np.array([150.0, 0, 120.0, 0, 400.0])   # fortemente viavel p/ C1 (2*150=300>200)
    xe = np.array([60.0, 0, 120.0, 0, 400.0])    # exposto p/ C1
    tau = eta_phi(C1, xe)[0]                      # limiar = eta no extremo exposto
    ok_glue = all(eta_phi(C1, t * xs + (1 - t) * xe)[0] >= tau - 1e-9
                  for t in np.linspace(0, 1, 41))
    p2 = check("segmento forte<->exposto inteiro no supernivel (gluing)", ok_glue)
    return {"pass": p1 and p2, "segments": 500, "worst_slack": round(float(worst), RD),
            "gluing_tau": round(float(tau), RD)}


# ------------------------------------------------------------------ T3
ETA_TOL = 1e-7      # folga aceita em eta (nao nas unidades da linha: residuo eps/4 numa linha de
                    # largura eps ja e erro 1/4 em eta)
LIN_RTOL = 1e-8     # folga aceita em terra e orcamento, relativa ao lado direito
COST_RTOL = 1e-7    # distancia relativa maxima ate o otimo exato (o SLSQP so confere: o custo
                    # gravado e o exato)


def _solved(r, what: str, objective, bounds: list, slacks: list, certified: float | None = None):
    """Aceita o resultado do SLSQP so com evidencia: limites das variaveis cumpridos sem folga,
    cada ``(folga(x), tolerancia)`` de ``slacks`` cumprida, custo recalculado em x e, alem disso,
    igual ao otimo exato (``certified``) ou, sem ele, convergencia declarada.

    O SLSQP pode parar com ``success=False`` ja no otimo (acontece em RC(0.5)), e uma falha
    de verdade nao e resultado: nem custo otimo, nem prova de inviabilidade."""
    x = np.asarray(r.x, float)
    problems = []
    if not np.all(np.isfinite(x)):
        problems.append("ponto nao finito")
    else:
        if any(v < lo or (hi is not None and v > hi) for v, (lo, hi) in zip(x, bounds)):
            problems.append("fora dos limites")
        problems += [f"folga {i} = {f(x):.2e}" for i, (f, tol) in enumerate(slacks)
                     if not f(x) >= -tol]
        fun = float(objective(x))
        if not abs(fun - float(r.fun)) <= 1e-12 * abs(fun):
            problems.append(f"custo declarado {float(r.fun)}, em x {fun}")
        if certified is None:
            if not r.success:
                problems.append("sem convergencia declarada")
        elif not abs(fun - certified) <= COST_RTOL * abs(certified):
            problems.append(f"custo {fun}, otimo exato {certified}")
    if problems:
        raise RuntimeError(f"{what}: SLSQP sem solucao confiavel (status {r.status}: "
                           f"{r.message}): " + "; ".join(problems))
    return r


def _exact(v) -> Fraction:
    """Dado do problema ou plano em fracao, igual para a linha do LP e para a nota.

    Inteiro (Python ou NumPy) entra sem passar por float, que perde unidades acima de 2^53.
    Um nao inteiro com ate 15 algarismos e lido como o decimal declarado (2.4 e 12/5, nao o
    binario vizinho); com mais algarismos veio de uma conta, e vale o binario exato."""
    if isinstance(v, Fraction):
        return v
    if isinstance(v, (int, np.integer)):
        return Fraction(int(v))
    v = float(v)
    dec = Decimal(repr(v))
    short = len(dec.normalize().as_tuple().digits) <= 15
    return Fraction(dec) if short and not v.is_integer() else Fraction(v)


def _linear_row(c: LPIntervalConstraint, tau, kappa=1) -> tuple[list[Fraction], Fraction]:
    """Linha linear exata equivalente a eta_DR_j >= tau quando so um coeficiente e incerto.

    Com Z ~ U[g - r, g] e g > 0: eta = 1 - g/(2r) se g <= r, e r/(2g) se g >= r. Logo
    eta >= tau  <=>  g <= h r, h = 2(1 - tau) para tau >= 1/2 e 1/(2 tau) abaixo disso.
    A pior cauda de massa 1/kappa e U[g - r/kappa, g]: basta trocar r por r/kappa."""
    tau, kappa = Fraction(tau), Fraction(kappa)
    hi = [_exact(v) for v in c.a_hi]
    width = [h - _exact(v) for h, v in zip(hi, c.a_lo)]
    if sum(w != 0 for w in width) != 1 or c.b_lo != c.b_hi or not 0 < tau <= 1:
        raise ValueError("a forma linear exige um unico coeficiente incerto e tau em (0, 1]")
    h = 2 * (1 - tau) if tau >= Fraction(1, 2) else 1 / (2 * tau)
    return [a - h / kappa * w for a, w in zip(hi, width)], _exact(c.b_lo)


def _exact_lp(cost: list[Fraction], rows: list) -> tuple[list[Fraction], Fraction] | None:
    """min cost.x s.a. a.x <= b para (a, b) em rows, x >= 0, com cost >= 0, em fracoes.

    Simplex dual com a regra de Bland: como cost >= 0, a base das folgas ja e dual viavel, e o
    metodo termina no otimo ou numa linha a.x <= b com a >= 0 e b < 0, que prova o vazio."""
    n, m = len(cost), len(rows)
    if any(v < 0 for v in cost):
        raise ValueError("custo negativo: a base inicial nao seria dual viavel")
    tab = [list(a) + [Fraction(i == k) for k in range(m)] + [b] for i, (a, b) in enumerate(rows)]
    red = list(cost) + [Fraction(0)] * (m + 1)
    basis = list(range(n, n + m))
    while True:
        leaving = [i for i in range(m) if tab[i][-1] < 0]
        if not leaving:
            x = [Fraction(0)] * (n + m)
            for i, j in enumerate(basis):
                x[j] = tab[i][-1]
            return x[:n], sum((c * v for c, v in zip(cost, x)), Fraction(0))
        p = min(leaving, key=lambda i: basis[i])
        entering = [j for j in range(n + m) if tab[p][j] < 0]
        if not entering:
            return None
        q = min(entering, key=lambda j: (red[j] / -tab[p][j], j))
        piv = tab[p][q]
        tab[p] = [v / piv for v in tab[p]]
        for i in range(m):
            if i != p and tab[i][q] != 0:
                f = tab[i][q]
                tab[i] = [v - f * w for v, w in zip(tab[i], tab[p])]
        f = red[q]
        red = [v - f * w for v, w in zip(red, tab[p])]
        basis[p] = q


def _farmer_optimum(tau, kappa=1) -> tuple[list[Fraction], Fraction] | None:
    """Otimo exato de RC(tau) (ou RC_DR) no fazendeiro: (x, custo), ou None se vazio."""
    rows = [_linear_row(c, tau, kappa) for c in CONS]
    rows.append(([_exact(v) for v in LAND], Fraction(500)))
    return _exact_lp([_exact(v) for v in COST], rows)


def solve_soyster() -> tuple[np.ndarray, float]:
    """LP Soyster: pior caso de cada linha (corner do box)."""
    res = linprog(COST, A_ub=np.array([[-2, -1, 0, 0, 0], [0, 0, -2.4, -1, 0],
                                       [0, 0, 0, 0, -16], [1, 0, 1, 0, 1]], float),
                  b_ub=np.array([-200, -240, -6000, 500.0]), bounds=[(0, None)] * 5,
                  method="highs")
    if res.status != 0:
        raise RuntimeError(f"Soyster: {res.message}")
    return res.x, float(res.fun)


RC_BOUNDS = [(0, 1000)] * 5


def _rc_slacks(tau: float, kappa: float) -> list:
    """Folgas de RC(tau) (kappa = 1) ou RC_DR: eta_j - tau na escala de eta, e a terra."""
    rows = [(lambda x, cj=cj: eta_dr(cj, x, kappa) - tau, ETA_TOL) for cj in CONS]
    return rows + [(lambda x: 500.0 - LAND @ x, LIN_RTOL * 500.0)]


def solve_rc_tau(tau: float, x_init: np.ndarray) -> tuple[np.ndarray, float]:
    """RC(tau): min c.x s.a. eta_j >= tau (forma (1-tau)[ghat]^+ - phi >= 0), terra, x>=0.

    Devolve o otimo exato (simplex em fracoes sobre a forma linear). O SLSQP resolve a forma
    convexa original, sem usar a reducao, e tem de chegar ao mesmo custo."""
    x_opt, cost = _farmer_optimum(tau)
    cons = [{"type": "ineq",
             "fun": (lambda x, cj=cj: rc_slack(cj, x, tau))}
            for cj in CONS]
    cons.append({"type": "ineq", "fun": lambda x: 500.0 - LAND @ x})
    r = minimize(lambda x: COST @ x, x_init, method="SLSQP", bounds=RC_BOUNDS,
                 constraints=cons, options={"maxiter": 400, "ftol": 1e-10})
    _solved(r, f"RC(tau={tau})", lambda x: COST @ x, RC_BOUNDS, _rc_slacks(tau, 1.0),
            certified=float(cost))
    return np.array([float(v) for v in x_opt]), float(cost)


def block_t3() -> Dict[str, Any]:
    print("T3: contraparte tau-hardness interpola ate Soyster")
    x_soy, cost_soy = solve_soyster()
    costs, xprev = [], x_soy * 1.0
    for tau in TAUS:
        xt, ct = solve_rc_tau(tau, xprev)
        costs.append(ct)
        xprev = xt
    mono = all(costs[i] <= costs[i + 1] + 1e-3 for i in range(len(costs) - 1))
    p1 = check("custo otimo nao-decrescente em tau (preco da hardness)", mono,
               "c*(tau)=" + ", ".join(f"{v:,.0f}" for v in costs))
    gap = abs(costs[-1] - cost_soy) / cost_soy
    p2 = check("tau max: custo -> custo Soyster", gap < 5e-3,
               f"c*={costs[-1]:,.0f} vs Soyster {cost_soy:,.0f} (gap {gap:.2%})")
    return {"pass": p1 and p2, "taus": list(TAUS),
            "costs": [round(v, RD) for v in costs],
            "soyster_cost": round(cost_soy, RD), "gap_at_tau_max": round(float(gap), RD)}


# ------------------------------------------------------------------ T4
def _feasible(tau, budget: float) -> bool:
    """Decide {x em X : eta_j >= tau, custo <= budget} em fracoes, sem tolerancia: compara o
    orcamento com o custo minimo exato. O ponto e conferido no engine fechado, em eta."""
    best = _farmer_optimum(tau)
    if best is None or best[1] > Fraction(budget):
        return False
    x = np.array([float(v) for v in best[0]])
    for c in CONS:
        # com beta no nivel do arredondamento de x, eta do engine nao diz nada
        if ghat(c, x) > 1e-6 * abs(c.b_lo) and eta_phi(c, x)[0] < float(tau) - ETA_TOL:
            raise RuntimeError(f"viabilidade(tau={tau}): LP exato e engine divergem")
    return True


def maximin_tau(budget: float) -> float:
    lo, hi = Fraction(0), Fraction(1)
    for _ in range(BISECT_ITERS):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if _feasible(mid, budget) else (lo, mid)
    return float(lo)


def block_t4() -> Dict[str, Any]:
    print("T4: maximin hardness por bissecao (viabilidade convexa)")
    _, cost_soy = solve_soyster()
    t_loose = maximin_tau(BUDGET_LOOSE * cost_soy)
    t_tight = maximin_tau(BUDGET_TIGHT * cost_soy)
    p1 = check("orcamento folgado: tau* ~ 1 (existe ponto fortemente viavel)",
               t_loose > 0.995, f"tau*={t_loose:.4f}")
    p2 = check("orcamento apertado: 0 < tau* < 1 e monotonia em orcamento",
               0.0 < t_tight < t_loose, f"tau*={t_tight:.4f}")
    return {"pass": p1 and p2, "budget_loose_factor": BUDGET_LOOSE,
            "budget_tight_factor": BUDGET_TIGHT,
            "tau_star_loose": round(float(t_loose), RD),
            "tau_star_tight": round(float(t_tight), RD)}


# ------------------------------------------------------------------ T5
def _kkt_ratios(con: LPIntervalConstraint, z: np.ndarray, costs: np.ndarray, eta: float,
                rng: np.random.Generator, N: int = KKT_MC_N) -> np.ndarray:
    """Razoes (E[a_i 1{Z>0}] - (1-eta) abar_i)/c_i; KKT de min phi/ghat com c.z = C0:
    interiores igualadas, em zero a razao satisfaz '>='."""
    A = rng.uniform(con.a_lo[: z.size], con.a_hi[: z.size], size=(N, z.size))
    Z = A @ z - con.b_lo
    act = (A * (Z > 0)[:, None]).mean(axis=0)
    return (act - (1 - eta) * con.a_hi[: z.size]) / costs


def block_t5() -> Dict[str, Any]:
    print("T5: KKT do maximo de eta sob orcamento (razoes de criticalidade)")
    rng = np.random.default_rng(SEED + 5)

    # (a) fazendeiro, orcamento abaixo do custo de viabilidade forte -> canto em y1=0
    C0 = 12_000.0

    def eta1_of(z: np.ndarray) -> float:
        return eta_phi(C1, np.array([z[0], z[1], 0, 0, 0]))[0]

    cons_a = [{"type": "eq", "fun": lambda z: 150 * z[0] + 238 * z[1] - C0}]
    r = minimize(lambda z: -eta1_of(z), np.array([60.0, 5.0]), method="SLSQP",
                 bounds=[(0, None)] * 2, constraints=cons_a,
                 options={"maxiter": 400, "ftol": 1e-12})
    _solved(r, "T5 canto", lambda z: -eta1_of(z), [(0, None)] * 2,
            [(lambda z: -abs(cons_a[0]["fun"](z)), LIN_RTOL * C0)])
    z_corner, eta1 = r.x, eta1_of(r.x)
    Cw = LPIntervalConstraint(np.array([-3.0, -1.0]), np.array([-2.0, -1.0]), -200.0, -200.0)
    rt = _kkt_ratios(Cw, z_corner, np.array([150.0, 238.0]), eta1, rng)
    corner_ok = z_corner[1] < 1e-3 and eta1 < 1 - 1e-6 and rt[1] >= rt[0] - 1e-6
    p1 = check("canto (y1=0): desigualdade KKT razao_y1 >= razao_x1, eta*<1", corner_ok,
               f"z*=({z_corner[0]:.1f},{z_corner[1]:.2f}), eta*={eta1:.4f}, "
               f"razoes=({rt[0]:.3e},{rt[1]:.3e})")

    # (b) duas fontes substituiveis (regime microrrede): otimo interior -> razoes igualadas
    #     Z = 10 - v_s x_s - v_w x_w, v_s~U[.10,.35], v_w~U[.10,.40]; custos (1.0, 1.1).
    CM = LPIntervalConstraint(np.array([-0.35, -0.40]), np.array([-0.10, -0.10]), -10.0, -10.0)
    cm_cost, BM = np.array([1.0, 1.1]), 60.0   # viabilidade forte custaria ~100

    def eta_m(z: np.ndarray) -> float:
        return eta_phi(CM, z)[0]

    cons_b = [{"type": "eq", "fun": lambda z: cm_cost @ z - BM}]
    r = minimize(lambda z: -eta_m(z), np.array([30.0, 25.0]), method="SLSQP",
                 bounds=[(0, None)] * 2, constraints=cons_b,
                 options={"maxiter": 500, "ftol": 1e-12})
    _solved(r, "T5 interior", lambda z: -eta_m(z), [(0, None)] * 2,
            [(lambda z: -abs(cons_b[0]["fun"](z)), LIN_RTOL * BM)])
    z, etam = r.x, eta_m(r.x)
    rt2 = _kkt_ratios(CM, z, cm_cost, etam, rng)
    spread = float(abs(rt2[0] - rt2[1]) / max(np.abs(rt2).max(), 1e-12))
    interior_ok = z.min() > 1e-2 and etam < 1 - 1e-6 and spread < 0.05
    p2 = check("interior (diversificacao): razoes de criticalidade igualadas", interior_ok,
               f"z*=({z[0]:.1f},{z[1]:.1f}), eta*={etam:.4f}, spread={spread:.2%}")
    return {"pass": p1 and p2,
            "corner_z": [round(float(v), RD) for v in z_corner.tolist()],
            "corner_eta": round(float(eta1), RD),
            "corner_ratios": [round(float(v), RD) for v in rt.tolist()],
            "interior_z": [round(float(v), RD) for v in z.tolist()],
            "interior_eta": round(float(etam), RD),
            "interior_spread": round(spread, RD)}


# ------------------------------------------------------------------ T6
def block_t6() -> Dict[str, Any]:
    print("T6: dual layer-cake E[Z^+] = sup_w E[wZ], w* = 1{Z>0}; cortes gerados globais")
    rng = np.random.default_rng(SEED + 6)
    x0 = np.array([80.0, 10.0, 50.0, 30.0, 300.0])
    Z = sample_Z(C2, x0, LAYERCAKE_MC_N, rng)
    phi_mc = float(np.maximum(Z, 0).mean())
    best_threshold = max(float(((Z > th) * Z).mean())
                         for th in np.quantile(Z, [0.1, 0.3, 0.5, 0.7, 0.9]))
    sup_ind = float(((Z > 0) * Z).mean())
    ok_lc = sup_ind >= best_threshold - 1e-9 and abs(sup_ind - phi_mc) < 1e-9
    p1 = check("w*=1{Z>0} atinge o sup; nenhum w testado o excede", ok_lc,
               f"E[Z^+]={phi_mc:.4f}")

    # Validade GLOBAL do corte gerado (thm:opt-rc(iii)): o corte separador construido
    # num x_hat violado (g_hat > 0, eta < tau) vale em AMBOS os ramos de S_j(tau) —
    # inclusive no ramo forte g_hat <= 0, onde a linha generica w fixa pode falhar.
    tau = 0.8
    # exposto p/ C1 com 0 < P(Z>0) < 1 (teste nao-trivial da premissa p > 1-tau):
    # Z = 200 - 70 v1, v1~U[2,3] => P(Z>0) ~ 0.857, eta ~ 0.571 < tau.
    xhat = np.array([70.0, 0.0, 0, 0, 0])
    eta_hat = eta_phi(C1, xhat)[0]
    N = 400_000
    A = rng.uniform(C1.a_lo, C1.a_hi, size=(N, 5))
    Zh = A @ xhat - C1.b_lo
    w = (Zh > 0.0)
    cut_a = (A * w[:, None]).mean(axis=0)           # E[a w*]
    cut_b = C1.b_lo * w.mean()                      # E[b w*] (b degenerado)
    p_viol = float(w.mean())
    separates = float(cut_a @ xhat - cut_b) > (1 - tau) * ghat(C1, xhat) - 1e-9
    worst_cut_slack = np.inf
    ok_cut = bool(separates and eta_hat < tau and p_viol > 1 - tau)
    for _ in range(300):
        x = rng.uniform(0, 300, size=5)
        g = ghat(C1, x)
        if g > 0 and eta_phi(C1, x)[0] < tau:
            continue                                # fora de S_j(tau): corte pode (deve) cortar
        slack = (1 - tau) * g - float(cut_a @ x - cut_b)
        worst_cut_slack = min(worst_cut_slack, slack)
        if slack < -2e-3 * (1 + abs(g)):            # tolerancia MC
            ok_cut = False
    p2 = check("corte gerado em x_hat violado vale em S inteiro (ramo forte incl.)", ok_cut,
               f"eta(x_hat)={eta_hat:.3f}, P(Z>0)={p_viol:.3f}>1-tau, "
               f"pior folga {worst_cut_slack:.2e}")
    return {"pass": p1 and p2, "phi_mc": round(phi_mc, RD), "sup_indicator": round(sup_ind, RD),
            "cut_tau": tau, "cut_eta_xhat": round(float(eta_hat), RD),
            "cut_p_viol": round(p_viol, RD),
            "cut_worst_slack": round(float(worst_cut_slack), RD)}


# ------------------------------------------------------------------ T7
DR_KAPPA = 3.0                      # banda de densidade de referencia para RC_DR
DR_TAUS = (0.50, 0.90, 0.99)


def _dr_exact(c: LPIntervalConstraint, x, kappa) -> tuple[Fraction, Fraction, Fraction]:
    """(beta, phi^kappa, eta_DR) em fracoes, com phi^kappa = CVaR_{1-1/kappa}(Z^+).

    Seja W = g - Z = soma U[0, r_k] a distancia ate o pior caso, G sua CDF e H = int_0 G.
    Rockafellar-Uryasev com q = g - w da  beta - phi^kappa = max_{0<=w<=g} w - kappa H(w),
    concava em w, de inclinacao 1 - kappa G(w). A busca e em t = w/g, na escala de beta, e a
    inclinacao no extremo esquerdo limita o que falta para o maximo: para-se quando
    (1 - kappa G(lo))(hi - lo) <= 2^-50. So ha busca com K >= 2 termos e quantil positivo; ai
    phi^kappa >= beta/(K+1), e o erro relativo de phi^kappa e no maximo (K+1) 2^-50. Nos outros
    casos a conta e exata. As somas alternadas sao exatas: em ponto flutuante elas perdem a
    cauda estreita e larguras muito diferentes."""
    xs = [_exact(v) for v in x]
    lo_a, hi_a = [[_exact(v) for v in a] for a in (c.a_lo, c.a_hi)]
    b_lo, b_hi = _exact(c.b_lo), _exact(c.b_hi)
    g = sum((max(p * v, q * v) for p, q, v in zip(lo_a, hi_a, xs)), Fraction(0)) - b_lo
    if g <= 0:
        return Fraction(0), Fraction(0), Fraction(1)
    widths = [abs((q - p) * v) for p, q, v in zip(lo_a, hi_a, xs)] + [b_hi - b_lo]
    widths = [w / g for w in widths if w != 0]
    if not widths:                # Z = g certo: a CDF e um degrau, sem quantil a resolver
        return g, g, Fraction(0)
    k, kap = len(widths), Fraction(kappa)
    nodes = [(Fraction(0), 1)]
    for w in widths:
        nodes += [(s + w, -sign) for s, sign in nodes]
    scale = kap / (math.factorial(k) * math.prod(widths))

    def slope(t: Fraction) -> Fraction:
        return 1 - scale * sum(sign * (t - s) ** k for s, sign in nodes if s < t)

    lo, hi, s_lo = Fraction(0), Fraction(1), Fraction(1)
    if slope(hi) >= 0:            # o quantil e <= 0: q* = 0
        lo = hi
    elif k == 1:                  # G linear: a raiz e racional
        lo = hi = widths[0] / kap
    while s_lo * (hi - lo) > Fraction(1, 2 ** 50):
        mid = (lo + hi) / 2
        s_mid = slope(mid)
        if s_mid >= 0:
            lo, s_lo = mid, s_mid
        else:
            hi = mid
    eta = lo - scale / (k + 1) * sum(sign * (lo - s) ** (k + 1) for s, sign in nodes if s < lo)
    return g, g * (1 - eta), eta


def eta_dr(c: LPIntervalConstraint, x: np.ndarray, kappa: float) -> float:
    """eta_DR = 1 - phi^kappa/beta, arredondada uma unica vez."""
    return float(_dr_exact(c, x, kappa)[2])


def phi_kappa(c: LPIntervalConstraint, x: np.ndarray, kappa: float) -> float:
    """phi^kappa = sup_{dQ/dP <= kappa} E_Q[Z^+], arredondada direto da fracao: refazer a conta
    com eta ja arredondada perde phi^kappa quando beta e muito maior que ele."""
    return float(_dr_exact(c, x, kappa)[1])


def solve_rc_dr(tau: float, x_init: np.ndarray) -> float:
    """Custo exato de RC_DR(tau) no fazendeiro, com kappa = DR_KAPPA, conferido pelo SLSQP."""
    cost = float(_farmer_optimum(tau, DR_KAPPA)[1])
    cons = [{"type": "ineq",
             "fun": (lambda x, cj=cj: (1 - tau) * max(ghat(cj, x), 0.0)
                     - phi_kappa(cj, x, DR_KAPPA))}
            for cj in CONS]
    cons.append({"type": "ineq", "fun": lambda x: 500.0 - LAND @ x})
    r = minimize(lambda x: COST @ x, x_init, method="SLSQP", bounds=RC_BOUNDS,
                 constraints=cons, options={"maxiter": 400, "ftol": 1e-10})
    _solved(r, f"RC_DR(tau={tau})", lambda x: COST @ x, RC_BOUNDS, _rc_slacks(tau, DR_KAPPA),
            certified=cost)
    return cost


def _scaled_constraint(s: float) -> LPIntervalConstraint:
    """C1 do fazendeiro com meias-larguras escaladas por s em torno dos centros fixos
    (a parametrizacao da lei de monotonicidade): a1 ~ U[-2.5-0.5s, -2.5+0.5s]."""
    return LPIntervalConstraint(np.array([-2.5 - 0.5 * s, -1.0]),
                                np.array([-2.5 + 0.5 * s, -1.0]),
                                -200.0, -200.0)


def block_t7() -> Dict[str, Any]:
    print("T7: eta_DR — CVaR exato vs banda extremal MC; convexidade; sanduiche; "
          "limite kappa->1; lei do sinal; RC_DR(tau)")
    rng = np.random.default_rng(SEED + 7)
    x0 = np.array([80.0, 10.0, 50.0, 30.0, 300.0])

    # (a) CVaR exato vs densidade extremal construida numericamente: kappa na pior
    #     fracao 1/kappa da cauda de Z^+ (peso fracionario na fronteira).
    ok_a, worst_rel = True, 0.0
    for kappa in (1.5, 3.0, 10.0):
        exact = phi_kappa(C2, x0, kappa)
        Z = sample_Z(C2, x0, 600_000, rng)
        Y = np.sort(np.maximum(Z, 0.0))[::-1]
        N = Y.size
        m = int(N / kappa)
        frac = N / kappa - m
        mc = kappa * (Y[:m].sum() + frac * (Y[m] if m < N else 0.0)) / N
        rel = abs(exact - mc) / max(abs(exact), 1e-12)
        worst_rel = max(worst_rel, rel)
        if rel > 1e-2:
            ok_a = False
    p_a = check("CVaR fechado = sup_Q E_Q[Z^+] (banda extremal MC, 3 kappas)", ok_a,
                f"pior erro rel {worst_rel:.2e}")

    # (b) convexidade de phi^kappa em segmentos aleatorios
    ok_b = True
    for _ in range(80):
        xa = rng.uniform(0, 400, size=5)
        xb = rng.uniform(0, 400, size=5)
        lam = rng.uniform()
        for c in CONS:
            pa, pb = phi_kappa(c, xa, DR_KAPPA), phi_kappa(c, xb, DR_KAPPA)
            pm = phi_kappa(c, lam * xa + (1 - lam) * xb, DR_KAPPA)
            if pm > lam * pa + (1 - lam) * pb + 1e-6 * (1 + abs(pa) + abs(pb)):
                ok_b = False
    p_b = check("phi^kappa convexa (80 segmentos x 3 restricoes)", ok_b)

    # (c) sanduiche: phi <= phi^kappa <= min(kappa phi, beta); eta_DR em [1-k(1-eta), eta]
    ok_c = True
    for _ in range(200):
        x = rng.uniform(0, 400, size=5)
        for c in CONS:
            g = ghat(c, x)
            if g <= 0:
                continue
            phi = eta_phi(c, x)[1]
            pk = phi_kappa(c, x, DR_KAPPA)
            if not (phi - 1e-9 <= pk <= min(DR_KAPPA * phi, g) + 1e-7 * (1 + g)):
                ok_c = False
    p_c = check("phi <= phi^kappa <= min(kappa phi, beta) (200 pontos)", ok_c)

    # (d) kappa -> 1: phi^kappa -> phi
    pk1 = phi_kappa(C2, x0, 1.0 + 1e-4)
    phi0 = eta_phi(C2, x0)[1]
    rel_d = abs(pk1 - phi0) / phi0
    p_d = check("limite kappa->1: phi^kappa -> phi", rel_d < 1e-3, f"err rel {rel_d:.2e}")

    # (e) colagem/superniveis de eta_DR: segmento forte<->exposto (analogo do T2)
    xs = np.array([150.0, 0, 120.0, 0, 400.0])
    xe = np.array([60.0, 0, 120.0, 0, 400.0])
    tau_g = eta_dr(C1, xe, DR_KAPPA)
    ok_e = all(eta_dr(C1, t * xs + (1 - t) * xe, DR_KAPPA) >= tau_g - 1e-9
               for t in np.linspace(0, 1, 41))
    p_e = check("superniveis de eta_DR: gluing forte<->exposto", ok_e,
                f"tau={tau_g:.4f}")

    # (f) lei do sinal de largura para eta_DR: sign d(eta_DR)/ds = sign(mu)
    #     (mesma parametrizacao da Prop. de monotonicidade; FD central em s)
    h = 1e-4
    signs_ok = True
    details = []
    for x1, mu_sign in ((85.0, -1.0), (75.0, +1.0)):   # mu = 200 - 2.5*x1
        x = np.array([x1, 0.0])
        for kappa in (1.5, DR_KAPPA):
            for s in (0.6, 1.0, 1.4):
                ep = eta_dr(_scaled_constraint(s + h), x, kappa)
                em = eta_dr(_scaled_constraint(s - h), x, kappa)
                d = (ep - em) / (2 * h)
                details.append(round(float(d), RD))
                if d * mu_sign <= 0:
                    signs_ok = False
    p_f = check("lei do sinal: sign(d eta_DR/ds) = sign(mu) (2 ramos x 2 kappas x 3 s)",
                signs_ok)

    # (g) RC_DR(tau) no fazendeiro: mais conservador que RC(tau), monotono, <= Soyster
    x_soy, cost_soy = solve_soyster()

    rc_costs = {tau: solve_rc_tau(tau, x_soy * 1.0)[1] for tau in DR_TAUS}
    dr_costs = []
    xprev = x_soy * 1.0
    for tau in DR_TAUS:
        ct = solve_rc_dr(tau, xprev)
        dr_costs.append(ct)
    ok_g = (all(dr_costs[i] <= dr_costs[i + 1] + 1e-3 for i in range(len(dr_costs) - 1))
            and all(dr_costs[i] >= rc_costs[tau] - 1e-3 for i, tau in enumerate(DR_TAUS))
            and dr_costs[-1] <= cost_soy * (1 + 1e-3))
    p_g = check("RC_DR(tau): monotono, >= RC(tau), <= Soyster", ok_g,
                "c*_DR=" + ", ".join(f"{v:,.0f}" for v in dr_costs))

    return {"pass": all((p_a, p_b, p_c, p_d, p_e, p_f, p_g)),
            "kappa": DR_KAPPA, "cvar_mc_worst_rel_err": round(float(worst_rel), RD),
            "kappa_to_1_rel_err": round(float(rel_d), RD),
            "sign_law_derivatives": details,
            "dr_taus": list(DR_TAUS),
            "rc_costs": [round(float(rc_costs[t]), RD) for t in DR_TAUS],
            "rc_dr_costs": [round(float(v), RD) for v in dr_costs],
            "soyster_cost": round(float(cost_soy), RD)}


# ------------------------------------------------------------------ main
def run() -> Dict[str, Any]:
    results: Dict[str, Any] = {
        "config": {"seed": SEED, "taus": list(TAUS), "rounding_decimals": RD,
                   "budget_loose_factor": BUDGET_LOOSE, "budget_tight_factor": BUDGET_TIGHT,
                   "bisect_iters": BISECT_ITERS, "dr_kappa": DR_KAPPA},
        "T1": block_t1(), "T2": block_t2(), "T3": block_t3(),
        "T4": block_t4(), "T5": block_t5(), "T6": block_t6(), "T7": block_t7(),
    }
    results["all_pass"] = all(results[k]["pass"]
                              for k in ("T1", "T2", "T3", "T4", "T5", "T6", "T7"))
    return results


def main() -> int:
    results = run()
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out = RESULTS_DIR / "eta_opt.json"
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"\nwrote {out}")
    if FAILURES:
        print("FALHAS:", FAILURES)
        return 1
    print("Todos os blocos T1-T7 verificados.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
