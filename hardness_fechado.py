from __future__ import annotations
from dataclasses import dataclass
from typing import List, Optional, Dict, Tuple
import bisect
import itertools as it
import math
import numpy as np


def powerset_indices(n: int):
    for r in range(n + 1):
        for comb in it.combinations(range(n), r):
            yield comb


def assert_integer_solution(
    x: np.ndarray, binary: bool = False, tol: float = 1e-9
) -> np.ndarray:
    """
    Valida que ``x`` é uma solução inteira e a retorna arredondada para inteiros exatos.

    A incerteza neste framework está nos *coeficientes* (uniformes contínuos), não nas
    variáveis de decisão. Logo nenhum cálculo de distribuição muda quando ``x`` é inteiro;
    esta função apenas garante a integralidade e elimina ruído de ponto flutuante.

    Parâmetros
    ----------
    x : np.ndarray
        Vetor solução candidato.
    binary : bool
        Se True, exige adicionalmente que cada componente esteja em {0, 1}.
    tol : float
        Tolerância para considerar uma componente como inteira.

    Retorno
    -------
    np.ndarray
        ``x`` arredondado para inteiros (dtype float, mantendo compatibilidade com o resto da API).

    Levanta
    -------
    ValueError
        Se alguma componente não for inteira (dentro de ``tol``) ou, com ``binary=True``,
        não pertencer a {0, 1}.
    """
    x = np.asarray(x, dtype=float).reshape(-1)
    x_round = np.round(x)
    if np.any(np.abs(x - x_round) > tol):
        bad = np.where(np.abs(x - x_round) > tol)[0]
        raise ValueError(
            f"Solução não inteira nas posições {bad.tolist()}: {x[bad].tolist()}."
        )
    if binary and np.any((x_round != 0.0) & (x_round != 1.0)):
        bad = np.where((x_round != 0.0) & (x_round != 1.0))[0]
        raise ValueError(
            f"Solução não binária (∉ {{0,1}}) nas posições {bad.tolist()}: {x_round[bad].tolist()}."
        )
    return x_round


# ---------------------------------------------------------------------------
# Aritmetica exata das somas alternadas
#
# A inclusao-exclusao de Irwin-Hall soma termos enormes de sinais opostos; em ponto
# flutuante ela cancela e devolve lixo quando as larguras sao muito diferentes (eta = 67).
# Todo float e um racional diadico, entao multiplicando os comprimentos por uma potencia
# de dois eles viram inteiros e a soma e feita SEM erro; so a divisao final arredonda.
#
# Uma "distribuicao" e um dicionario {(a, p): c} que representa sum c [y-a]_+^p / p!
# (p = -1 e a massa pontual em a). Somar variaveis independentes e convoluir:
# (a, p, c) * (a', p', c') = (a+a', p+p'+1, c c').
# ---------------------------------------------------------------------------

Terms = Dict[Tuple[int, int], int]


def _dyadic_scale(values) -> int:
    """Menor potencia de dois que torna inteiros todos os floats dados."""
    return max((float(v).as_integer_ratio()[1] for v in values), default=1)


def _to_int(value: float, scale: int) -> int:
    num, den = float(value).as_integer_ratio()
    return num * (scale // den)


def _convolve(a: Terms, b: Terms) -> Terms:
    out: Terms = {}
    for (sa, pa), ca in a.items():
        for (sb, pb), cb in b.items():
            key = (sa + sb, pa + pb + 1)
            out[key] = out.get(key, 0) + ca * cb
    return {k: c for k, c in out.items() if c}


class _ExactSum:
    """Convolucao de fatores avaliada por "meet in the middle".

    Os fatores sao divididos em duas metades expandidas separadamente; a metade da
    direita guarda momentos acumulados sum c (-a)^k sobre os deslocamentos ordenados.
    Com K uniformes o custo por ponto e O(2^{K/2} K), nao O(2^K).
    """

    def __init__(self, factors: List[Terms]):
        halves: List[Terms] = [{(0, -1): 1}, {(0, -1): 1}]
        for f in sorted(factors, key=len, reverse=True):
            i = 0 if len(halves[0]) <= len(halves[1]) else 1
            halves[i] = _convolve(halves[i], f)
        self.left, right = halves
        groups: Dict[int, List[Tuple[int, int]]] = {}
        for (a, p), c in right.items():
            groups.setdefault(p, []).append((a, c))
        self.right = {p: sorted(g) for p, g in groups.items()}
        self.max_left = max((p for _, p in self.left), default=-1)
        self.max_right = max(self.right, default=-1)
        self._moments: Dict[Tuple[int, int], List[List[int]]] = {}

    def _prefix_moments(self, q: int, order: int) -> List[List[int]]:
        rows = self._moments.get((q, order))
        if rows is None:
            terms = self.right[q]
            powers = [c for _, c in terms]
            rows = []
            for _ in range(order + 1):
                rows.append(list(it.accumulate(powers, initial=0)))
                powers = [-a * v for (a, _), v in zip(terms, powers)]
            self._moments[(q, order)] = rows
        return rows

    def value(self, y: int, f: int, off: int) -> Tuple[int, int]:
        """Avalia no ponto y/f, integrando ``off - 1`` vezes (off=2: CDF; off=3: sua integral).

        Retorna (num, den) inteiros com valor exato num/den (f: potencia de dois)."""
        top = self.max_left + self.max_right + off
        if top < 0:
            return 0, 1
        fact = [math.factorial(n) for n in range(top + 1)]
        total = 0
        for q, terms in self.right.items():
            shifts = [a for a, _ in terms]
            binom: Dict[int, List[int]] = {}
            moments: Dict[int, List[List[int]]] = {}
            for (a, p), c in self.left.items():
                x = y - a * f
                if x < 0:
                    continue
                n = p + q + off
                if n not in binom:
                    binom[n] = [math.comb(n, k) * f ** k for k in range(n + 1)]
                    moments[n] = self._prefix_moments(q, n)
                # termos com a' f <= x (em n = 0 o atomo na borda conta)
                i = bisect.bisect_right(shifts, x // f)
                h = 0
                for comb, row in zip(binom[n], moments[n]):
                    h = h * x + comb * row[i]
                total += c * h * (fact[top] // fact[n]) * f ** (top - n)
        return total, fact[top] * f ** top


def _uniform_factor(width: int) -> Terms:
    """width * densidade de U[0, width]."""
    return {(0, 0): 1, (width, 0): -1}


def _split_point(t: float, scale: int) -> Tuple[int, int]:
    """t * scale como fracao y/f com f potencia de dois."""
    num, den = float(t).as_integer_ratio()
    if den <= scale:
        return num * (scale // den), 1
    return num, den // scale


def positive_part_terms(L: int, r: List[int]) -> Tuple[Terms, int]:
    """
    Distribuicao de Z^+ (atomo P(Z <= 0) em 0 mais a densidade de Z restrita a y > 0),
    com Z = L + soma de U[0, r_k] em unidades inteiras. Retorna (termos, denominador).

    Deslocamentos tau_J <= 0 estao sempre "ativos" em y >= 0 e sao expandidos em
    monomios [y]_+^d; so os tau_J > 0 permanecem como potencias truncadas. Manter o
    deslocamento negativo vazaria a massa de y < 0 para a convolucao.
    """
    K = len(r)
    p = K - 1
    fact_K = math.factorial(K)
    signed: Dict[int, int] = {L: 1}  # tau_J -> soma dos sinais (-1)^|J|
    for width in r:
        nxt = dict(signed)
        for tau, c in signed.items():
            nxt[tau + width] = nxt.get(tau + width, 0) - c
        signed = nxt
    terms: Terms = {}
    atom = 0
    mono = [0] * K
    for tau, c in signed.items():
        if tau > 0:
            terms[(tau, p)] = c * fact_K
        else:
            atom += c * (-tau) ** K
            for d in range(K):
                mono[d] += c * (fact_K // math.factorial(p - d)) * (-tau) ** (p - d)
    for d in range(K):
        if mono[d]:
            terms[(0, d)] = mono[d]
    if atom:
        terms[(0, -1)] = atom
    return {k: v for k, v in terms.items() if v}, fact_K * math.prod(r)


def _flat_term_count(L: int, r: List[int]) -> int:
    """Termos de Z^+ contados sem agrupar tau_J iguais (limite ``max_terms``)."""
    K = len(r)
    sums = [L]
    for width in r:
        sums += [tau + width for tau in sums]
    positive = sum(1 for tau in sums if tau > 0)
    terms, _ = positive_part_terms(L, r)
    return positive + sum(1 for (tau, p) in terms if tau == 0 and p >= 0)


@dataclass
class GeneralizedUniformSum:
    l: np.ndarray  # (K,)
    r: np.ndarray  # (K,)

    def __post_init__(self):
        self.l = np.asarray(self.l, dtype=float).reshape(-1)
        self.r = np.asarray(self.r, dtype=float).reshape(-1)
        if self.l.shape != self.r.shape:
            raise ValueError("l e r devem ter o mesmo shape.")
        if np.any(self.r <= 0):
            raise ValueError("Todos os r_k devem ser > 0.")
        if not (np.all(np.isfinite(self.l)) and np.all(np.isfinite(self.r))):
            raise ValueError("l e r devem ser finitos.")
        self.K = int(self.r.size)
        self.L = float(self.l.sum())
        self.R = float(np.prod(self.r))
        self._scale = _dyadic_scale([*self.l, *self.r])
        self._L_int = sum(_to_int(v, self._scale) for v in self.l)
        widths = [_to_int(v, self._scale) for v in self.r]
        self._den = math.prod(widths)
        self._sum = _ExactSum([_uniform_factor(w) for w in widths])

    def _at(self, t: float, off: int) -> Tuple[int, int, int]:
        """Soma exata em t - L: (num, den, f)."""
        y, f = _split_point(t, self._scale)
        num, den = self._sum.value(y - self._L_int * f, f, off)
        return num, den * self._den, f

    def F(self, t: float) -> float:
        """CDF exata (arredondada uma unica vez)."""
        num, den, _ = self._at(t, 2)
        return num / den

    def quantile(self, q: float, tol: Optional[float] = None) -> float:
        """Inversa generalizada inf{t : F(t) >= q} por bissecao (F e monotona continua).

        Suporte de Z e [L, L + sum r_k]; trechos planos sao tratados corretamente pela
        bissecao de predicado. Usada pelo baseline de chance exato (quantis por restricao
        no fallback de escala, R4 Claim 7)."""
        if not 0.0 <= q <= 1.0:
            raise ValueError("q deve estar em [0, 1].")
        lo = self.L
        hi = self.L + float(self.r.sum())
        if q <= 0.0:
            return lo
        if q >= 1.0:
            return hi
        if tol is None:
            tol = max(1e-12, 1e-9 * (hi - lo))
        while hi - lo > tol:
            mid = 0.5 * (lo + hi)
            if not lo < mid < hi:  # floats adjacentes: nao ha mais o que dividir
                break
            if self.F(mid) >= q:
                hi = mid
            else:
                lo = mid
        return hi

    def integral_F_0_T(self, T: float) -> float:
        """
        Integral exata: ∫_0^T F_Z(t) dt
        = 1/(K! R (K+1)) * sum_J (-1)^{|J|} ( [T-τ_J]_+^{K+1} - [ -τ_J ]_+^{K+1} ).
        """
        num_T, den_T, f_T = self._at(T, 3)
        num_0, den_0, f_0 = self._at(0.0, 3)
        # denominadores diferem por uma potencia de f (potencia de dois)
        den = max(den_T, den_0)
        return (num_T * (den // den_T) - num_0 * (den // den_0)) / (den * self._scale)

    def pi_at_zero(self) -> float:
        return self.F(0.0)

    def params(self) -> Tuple[float, np.ndarray, int, float]:
        """Retorna (L, r, K, R)."""
        return self.L, self.r.copy(), self.K, self.R


@dataclass
class DegenerateViolation:
    """Distribuicao degenerada Z ≡ c (nenhum termo aleatorio em x): massa pontual.

    Corrige o bug latente da versao anterior de ``build_distribution``, que modelava o
    caso deterministico com um uniforme "de mentira" de largura 1 E somava o offset em
    dobro — produzindo η (e η_DR) fora de [0,1] em restricoes totalmente deterministicas
    com violacao positiva (ex.: η_DR = −1.008 em vez de 0; achado da verificacao R5).
    Implementa a mesma API duck-type de ``GeneralizedUniformSum``: F, quantile,
    integral_F_0_T, pi_at_zero, params, e os atributos L, r, K, R.
    """
    c: float

    def __post_init__(self):
        self.l = np.array([self.c])
        self.r = np.zeros(0)
        self.K = 0
        self.L = float(self.c)
        self.R = 1.0

    def F(self, t: float) -> float:
        return 1.0 if t >= self.c else 0.0

    def quantile(self, q: float, tol: Optional[float] = None) -> float:
        if not 0.0 <= q <= 1.0:
            raise ValueError("q deve estar em [0, 1].")
        return float(self.c)

    def integral_F_0_T(self, T: float) -> float:
        # ∫_0^T 1{t >= c} dt = max(0, T - max(c, 0)) para T >= 0
        return max(0.0, float(T) - max(float(self.c), 0.0))

    def pi_at_zero(self) -> float:
        return 1.0 if self.c <= 0.0 else 0.0

    def params(self) -> Tuple[float, np.ndarray, int, float]:
        return self.L, self.r.copy(), self.K, self.R


class AggregateCDFIntractable(ValueError):
    """A construcao explicita de F_S excede os limites (restricoes ativas ou termos)."""


@dataclass
class AggregateViolationCDF:
    """CDF agregada exata F_S de S = sum_j Z_j^+ (observação ``rem:FS`` do artigo; Assunção 1 de
    independência).

    F_S(t) = 0 para t < 0 e = 1 para t >= B; em [0, B) e a convolucao exata das
    distribuicoes dos Z_j^+ (``_ExactSum``). ``atom`` = prod_j pi_j = P(S = 0).
    """
    atom: float
    B: float
    exact: Optional[_ExactSum] = None
    den: int = 1
    scale: int = 1
    origin: int = 0  # ponto de ``exact`` = t * scale - origin

    def _value(self, t: float, off: int) -> Tuple[int, int, int]:
        y, f = _split_point(t, self.scale)
        num, den = self.exact.value(y - self.origin * f, f, off)
        return num, den * self.den, f

    def F(self, t: float) -> float:
        """F_S(t) exata."""
        if t < 0.0:
            return 0.0
        if self.B <= 0.0 or t >= self.B:
            return 1.0
        num, den, _ = self._value(t, 2)
        return num / den

    def integral_0_to(self, T: float) -> float:
        """∫_0^T F_S(t) dt exata (T <= B)."""
        T = min(max(T, 0.0), self.B)
        if self.B <= 0.0:
            return 0.0
        num_T, den_T, _ = self._value(T, 3)
        num_0, den_0, _ = self._value(0.0, 3)
        den = max(den_T, den_0)
        return (num_T * (den // den_T) - num_0 * (den // den_0)) / (den * self.scale)

    def quantile(self, q: float, tol: Optional[float] = None) -> float:
        """Quantil exato inf{t : F_S(t) >= q} por bissecao em [0, B].

        S >= 0 q.c., entao q <= atom = P(S = 0) da quantil 0 (curto-circuito)."""
        if not 0.0 <= q <= 1.0:
            raise ValueError("q deve estar em [0, 1].")
        if self.B <= 0.0 or q <= self.atom:
            return 0.0
        if q >= 1.0:
            return self.B
        if tol is None:
            tol = max(1e-12, 1e-9 * self.B)
        lo, hi = 0.0, self.B
        while hi - lo > tol:
            mid = 0.5 * (lo + hi)
            if not lo < mid < hi:
                break
            if self.F(mid) >= q:
                hi = mid
            else:
                lo = mid
        return hi


@dataclass
class LPIntervalConstraint:
    a_lo: np.ndarray  # (n,)
    a_hi: np.ndarray  # (n,)
    b_lo: float
    b_hi: float

    def build_distribution(self, x: np.ndarray) -> Tuple[GeneralizedUniformSum, Dict]:
        x = np.asarray(x, dtype=float).reshape(-1)
        a_lo = np.asarray(self.a_lo, dtype=float).reshape(-1)
        a_hi = np.asarray(self.a_hi, dtype=float).reshape(-1)
        if a_lo.shape != a_hi.shape or a_lo.shape != x.shape:
            raise ValueError("Dimensões incompatíveis entre a_lo, a_hi e x.")

        # Intervalos já no sinal de x: Y_i ~ Uniform[p_i, q_i]
        p = np.minimum(a_lo * x, a_hi * x)
        q = np.maximum(a_lo * x, a_hi * x)

        # Termo de b: W ~ Uniform[-b_hi, -b_lo]
        l_terms = list(p) + [-float(self.b_hi)]
        r_terms = list(q - p)
        rb = float(self.b_hi - self.b_lo)
        if rb > 0:
            r_terms.append(rb)

        # >>> NOVO: separar offset determinístico dos termos aleatórios
        offset_const = 0.0
        l_rand: List[float] = []
        r_rand: List[float] = []

        # pareie por índice: termos aleatórios têm r>0; determinísticos r=0 somam no offset
        # OBS: r_terms deve ter mesmo comprimento lógico de l_terms para os termos tratados
        #      aqui consideramos os primeiros len(r_terms) termos (os demais l sem r>0 são offsets)
        for i in range(len(r_terms)):
            li = l_terms[i]
            ri = r_terms[i]
            if ri > 0:
                l_rand.append(li)
                r_rand.append(ri)
            else:
                offset_const += li

        # Se houver sobras de l_terms sem r correspondente, também viram offset
        if len(l_terms) > len(r_terms):
            for i in range(len(r_terms), len(l_terms)):
                offset_const += l_terms[i]

        # Brittleness sup Z_j = sum q_i - b_lo (Já está correto)
        beta_sup = float(q.sum() - self.b_lo)
        beta_j = max(beta_sup, 0.0)

        # Caso sem termos aleatórios: Z_j ≡ offset_const, deterministico — massa pontual
        # exata (corrige o uniforme "de mentira" + offset em dobro da versao anterior).
        if len(r_rand) == 0:
            gus = DegenerateViolation(c=offset_const)
        else:
            # injeta o offset constante no primeiro termo aleatório
            l_rand[0] += offset_const
            gus = GeneralizedUniformSum(l=np.array(l_rand, dtype=float),
                                        r=np.array(r_rand, dtype=float))

        L, r_params, K, R = gus.params()
        info = dict(
            p=p, q=q, L=L, r=r_params, K=K, R=R,
            beta_sup=beta_sup, beta=beta_j
        )
        return gus, info



@dataclass
class OPUUHardness:
    """
    Calculadora de hardness para programas com incerteza intervalar nos coeficientes.

    Variáveis de decisão inteiras / 0-1 são suportadas nativamente: como a aleatoriedade está
    nos coeficientes contínuos (uniformes sobre os intervalos), a distribuição da violação
    Z_j = a·x − b é válida para qualquer ``x`` fixo, inteiro ou contínuo. Para programas
    inteiros, use ``hardness_integer``/``compare_solutions``, que apenas validam a integralidade
    de ``x`` e delegam ao mesmo cálculo fechado.
    """
    constraints: List[LPIntervalConstraint]
    weights: Optional[np.ndarray] = None  # para mode="weighted"

    def _build_all(self, x: np.ndarray):
        m = len(self.constraints)
        dists: List[GeneralizedUniformSum] = []
        infos: List[Dict] = []
        pis = np.zeros(m)
        betas = np.zeros(m)
        int_F = np.zeros(m)    # ∫_0^{β_j} F_{Z_j}(t) dt (0 quando β_j = 0)
        E_Zplus = np.zeros(m)  # E[Z_j^+] = β_j − ∫_0^{β_j} F_{Z_j}  (identidade da violação média)
        Ls: List[float] = []
        rs: List[np.ndarray] = []
        Ks: List[int] = []
        Rs: List[float] = []

        for j, cj in enumerate(self.constraints):
            gus, info = cj.build_distribution(x)
            dists.append(gus)
            infos.append(info)
            pis[j] = gus.pi_at_zero()
            betas[j] = info["beta"]
            if betas[j] > 0.0:
                int_F[j] = gus.integral_F_0_T(betas[j])
                E_Zplus[j] = betas[j] - int_F[j]  # >= 0: F <= 1 e exata
            Ls.append(info["L"])
            rs.append(info["r"])
            Ks.append(info["K"])
            Rs.append(info["R"])

        return dict(dists=dists, infos=infos, pis=pis, betas=betas, int_F=int_F,
                    E_Zplus=E_Zplus, p_viol=1.0 - pis, Ls=Ls, rs=rs, Ks=Ks, Rs=Rs)

    # ---------- Modo "weighted" ----------
    def hardness_weighted(self, x: np.ndarray, weights: Optional[np.ndarray] = None) -> Dict:
        cache = self._build_all(x)
        betas = cache["betas"]
        m = len(self.constraints)

        if weights is None:
            if self.weights is None:
                w = np.ones(m) / m
            else:
                w = np.asarray(self.weights, dtype=float).reshape(-1)
        else:
            w = np.asarray(weights, dtype=float).reshape(-1)
        if w.size != m:
            raise ValueError("weights deve ter tamanho m.")
        if not np.isclose(w.sum(), 1.0):
            w = w / w.sum()

        etas_j = np.zeros(m)
        for j in range(m):
            beta_j = betas[j]
            if beta_j == 0.0:
                etas_j[j] = 1.0
            else:
                etas_j[j] = cache["int_F"][j] / beta_j

        return dict(
            mode="weighted",
            # media ponderada: dividir por sum(w) mantem [0, 1] mesmo se sum(w) != 1.0
            eta=float((w * etas_j).sum() / w.sum()),
            etas_per_constraint=etas_j,
            betas=betas,
            weights=w,
            pis=cache["pis"],
            expected_violation_per_constraint=cache["E_Zplus"],
            p_violation_per_constraint=cache["p_viol"],
            details=cache
        )

    # ---------- Modo "aggregated" (caminho linear em m) ----------
    def hardness_aggregated(self, x: np.ndarray) -> Dict:
        """
        Calcula η_agg = 1 − E[S]/B = 1 − (Σ_j E[Z_j^+]) / (Σ_j β_j), com S = Σ_j Z_j^+.

        Pela identidade da violação média (Lema 1 do artigo; ``proofs/02-recovery.md``) e
        pela *linearidade da esperança* (``proofs/07-aggregated.md``, corolário O(m)),
        η_agg não precisa da CDF agregada F_S: bastam as m médias truncadas por restrição,
        E[Z_j^+] = β_j − ∫_0^{β_j} F_{Z_j}, cada uma exata via ``integral_F_0_T``
        (custo O(2^{K_j})). O custo total é O(Σ_j 2^{K_j}) — linear em m com K_j limitado —
        e a linearidade NÃO exige independência entre restrições.

        O valor é matematicamente idêntico ao do caminho exponencial via F_S
        (``hardness_aggregated_fs``), mantido apenas como validação cruzada
        dessa fórmula de F_S (observação ``rem:FS`` do artigo).
        """
        cache = self._build_all(x)
        pis = cache["pis"]
        betas = cache["betas"]
        E_Zplus = cache["E_Zplus"]
        m = len(self.constraints)

        B = float(betas.sum())
        if B == 0.0:
            return dict(
                mode="aggregated", eta=1.0, beta_sum=0.0, pis=pis, betas=betas,
                etas_per_constraint=np.ones(m),
                expected_violation_per_constraint=E_Zplus,
                p_violation_per_constraint=cache["p_viol"],
                details=cache,
            )

        eta = 1.0 - float(E_Zplus.sum()) / B

        etas_j = np.ones(m)
        for j in range(m):
            if betas[j] > 0.0:
                etas_j[j] = 1.0 - E_Zplus[j] / betas[j]

        return dict(
            mode="aggregated",
            eta=eta,
            beta_sum=B,
            pis=pis,
            betas=betas,
            etas_per_constraint=etas_j,
            expected_violation_per_constraint=E_Zplus,
            p_violation_per_constraint=cache["p_viol"],
            details=cache,
        )

    # ---------- Modo "aggregated_fs" (CDF agregada exata; validação cruzada) ----------
    def hardness_aggregated_fs(self, x: np.ndarray) -> Dict:
        """
        Calcula η = (1/B) ∫_0^{B} F_S(t) dt para S = Σ_j Z_j^+, com B = Σ_j β_j,
        construindo a CDF agregada F_S explicitamente (observação ``rem:FS`` do artigo).

        ATENÇÃO: custo exponencial no número de restrições *ativas* (2^|ativas|) e no
        produto dos termos por restrição — use apenas como validação cruzada do caminho
        linear ``hardness_aggregated`` (valor idêntico) ou quando F_S em si for necessária
        (quantis, P(S ≤ t)). Nenhum experimento usa este caminho. Requer independência
        entre restrições (Assunção 1 do artigo).

        F_S é a CDF da soma das *partes positivas* das violações. Para obtê-la corretamente,
        cada Z_j^+ é tratada como átomo π_j em 0 mais densidade f_{Z_j}(y) restrita a y>0.
        Essa densidade truncada é expandida (``positive_part_terms``) como potências truncadas
        de deslocamento ≥ 0; a convolução sobre o subconjunto ativo B usa a identidade
        [y-a]_+^{p} * [y-a']_+^{p'} = (p! p'!/(p+p'+1)!) [y-a-a']_+^{p+p'+1}.

        Versões anteriores convoluíam a densidade *completa* de Z_j (incluindo a massa em
        y<0), o que produzia F_S(t) > 1 e η > 1 sempre que alguma restrição podia ser
        satisfeita (L_j < 0, π_j > 0). Esta versão é correta em todos os casos; foi validada
        contra Monte Carlo (η_fechado ≈ η_MC).
        """
        cache = self._build_all(x)
        pis = cache["pis"]
        betas = cache["betas"]

        B = float(betas.sum())
        if B == 0.0:
            return dict(mode="aggregated_fs", eta=1.0, beta_sum=0.0, pis=pis, betas=betas, details=cache)

        try:
            cdf = self.aggregate_cdf(x, _cache=cache)
        except AggregateCDFIntractable as exc:
            raise ValueError(str(exc)) from exc

        eta = float(cdf.integral_0_to(B) / B)
        return dict(
            mode="aggregated_fs",
            eta=eta,
            beta_sum=B,
            pis=pis,
            betas=betas,
            details=cache
        )

    def aggregate_cdf(self, x: np.ndarray, max_active: int = 12,
                      max_terms: int = 2_000_000, _cache: Optional[Dict] = None
                      ) -> AggregateViolationCDF:
        """Constroi a CDF agregada exata F_S como objeto avaliavel (observação ``rem:FS``).

        Mesma enumeracao subconjuntos x produto-cartesiano de ``hardness_aggregated_fs``,
        mas coletando os termos (coef, shift, expo) em vez de integra-los inline — assim
        F_S(t), ∫_0^T F_S e o quantil exato ficam disponiveis (chance exato, R4 Claim 7).

        Levanta ``AggregateCDFIntractable`` quando o numero de restricoes ativas excede
        ``max_active`` OU o numero de termos achatados excede ``max_terms`` (o custo real
        e o produto dos termos por restricao, nao so 2^|ativas|).
        """
        cache = self._build_all(x) if _cache is None else _cache
        pis = cache["pis"]
        betas = cache["betas"]
        dists = cache["dists"]
        Ks = cache["Ks"]
        B = float(betas.sum())
        atom = float(np.prod(pis))
        if B == 0.0:
            # Nenhuma restricao pode violar: S = 0 q.c., F_S(t >= 0) = 1.
            return AggregateViolationCDF(atom=1.0, B=0.0)

        m = len(self.constraints)
        # Restricoes com beta_j = 0 nunca sao violadas (Z_j^+ = 0, pi_j = 1): puro atomo.
        active = [j for j in range(m) if betas[j] > 0.0]
        if any(Ks[j] == 0 for j in active):
            # Restricao ativa deterministica (massa pontual): a convolucao de
            # positive_part_terms assume pecas continuas. Caia para o caminho
            # por-restricao (quantis exatos), que trata o caso degenerado.
            raise AggregateCDFIntractable(
                "F_S explicita indisponivel: restricao ativa deterministica (K=0); "
                "use mode='aggregated' ou quantis por restricao."
            )
        if len(active) > max_active:
            raise AggregateCDFIntractable(
                f"F_S explicita (aggregated_fs) e exponencial no numero de restricoes "
                f"ativas (2^{len(active)} subconjuntos > 2^{max_active}); use "
                "mode='aggregated' (caminho linear, valor identico) ou quantis por restricao."
            )
        if len(active) == 1:
            # Uma so restricao ativa: F_S = F_Z em t >= 0. Reusa a soma sobre os K termos
            # (2^{K/2}), muito mais barata que expandir a densidade de Z^+ (2^K).
            d = dists[active[0]]
            if 2 ** d.K > max_terms:
                raise AggregateCDFIntractable(
                    f"F_S explicita teria 2^{d.K} termos (> {max_terms}); "
                    "use mode='aggregated' ou quantis por restricao."
                )
            return AggregateViolationCDF(atom=atom, B=B, exact=d._sum, den=d._den,
                                         scale=d._scale, origin=d._L_int)

        # Uma unica escala diadica para todas as restricoes ativas.
        scale = max((dists[j]._scale for j in active), default=1)
        parts = []
        for j in active:
            d = dists[j]
            factor = scale // d._scale
            parts.append((d._L_int * factor, [_to_int(w, scale) for w in d.r]))
        # prod(1 + n_j) - 1: termos achatados sobre todos os subconjuntos ativos
        n_flat = math.prod(1 + _flat_term_count(L, r) for L, r in parts) - 1
        if n_flat > max_terms:
            raise AggregateCDFIntractable(
                f"F_S explicita teria {n_flat} termos achatados (> {max_terms}); "
                "use mode='aggregated' ou quantis por restricao."
            )

        factors: List[Terms] = []
        den = 1
        for L, r in parts:
            terms, d = positive_part_terms(L, r)
            factors.append(terms)
            den *= d

        return AggregateViolationCDF(atom=atom, B=B, exact=_ExactSum(factors),
                                     den=den, scale=scale)

    def hardness(self, x: np.ndarray, mode: str = "weighted", weights: Optional[np.ndarray] = None) -> Dict:
        """
        Interface única:
          - mode="weighted": definição somando por restrição (requer pesos).
          - mode="aggregated": η_agg = 1 − E[S]/B via médias truncadas (linear em m; sem pesos).
          - mode="aggregated_fs": idem via CDF agregada F_S explícita (exponencial em m;
            apenas validação cruzada da fórmula de F_S).
        """
        if mode == "weighted":
            return self.hardness_weighted(x, weights=weights)
        elif mode == "aggregated":
            return self.hardness_aggregated(x)
        elif mode == "aggregated_fs":
            return self.hardness_aggregated_fs(x)
        else:
            raise ValueError('mode deve ser "weighted", "aggregated" ou "aggregated_fs".')

    # ---------- Programas inteiros ----------
    def hardness_integer(
        self,
        x: np.ndarray,
        mode: str = "weighted",
        weights: Optional[np.ndarray] = None,
        binary: bool = False,
    ) -> Dict:
        """
        Hardness de uma solução *inteira* fixa.

        Valida a integralidade de ``x`` (via ``assert_integer_solution``) e delega ao cálculo
        fechado usual — a distribuição da violação não muda por ``x`` ser inteiro, pois a
        incerteza está nos coeficientes contínuos. Use ``binary=True`` para exigir ``x ∈ {0,1}``.
        """
        x_int = assert_integer_solution(x, binary=binary)
        res = self.hardness(x_int, mode=mode, weights=weights)
        res["integer"] = True
        return res

    def compare_solutions(
        self,
        X,
        mode: str = "weighted",
        weights: Optional[np.ndarray] = None,
        labels: Optional[List[str]] = None,
        require_integer: bool = True,
        binary: bool = False,
    ) -> List[Dict[str, object]]:
        """
        Avalia e ranqueia várias soluções candidatas pelo hardness η (maior = mais robusta).

        Parâmetros
        ----------
        X : iterável de vetores solução (lista de arrays ou array 2D (n_sol, n_vars)).
        require_integer : bool
            Se True (padrão), valida que cada solução é inteira antes de avaliar.
        binary : bool
            Se True, exige soluções binárias (implica ``require_integer``).

        Retorno
        -------
        Lista de dicts ``{"label", "eta", "betas"}`` ordenada por ``eta`` decrescente.
        """
        X = [np.asarray(xi, dtype=float).reshape(-1) for xi in X]
        if labels is None:
            labels = [f"sol_{i}" for i in range(len(X))]
        elif len(labels) != len(X):
            raise ValueError("labels deve ter o mesmo comprimento de X.")

        rows: List[Dict[str, object]] = []
        for label, xi in zip(labels, X):
            if require_integer or binary:
                res = self.hardness_integer(xi, mode=mode, weights=weights, binary=binary)
            else:
                res = self.hardness(xi, mode=mode, weights=weights)
            rows.append({
                "label": label,
                "eta": float(res["eta"]),
                # mode="aggregated" omite "betas" no caso totalmente viável (B=0)
                "betas": res.get("betas"),
            })

        rows.sort(key=lambda r: r["eta"], reverse=True)
        return rows


def plantation_vs_aquisition():
    import numpy as np
    import matplotlib.pyplot as plt

    # --------- Construção das 3 restrições com intervalos ---------

    # (1) Trigo: 200 - (v1*x1 + y1) <= 0, com v1 ∈ [2,3]  ⇒  -v1 ∈ [-3, -2]
    a1_lo = np.array([-3.0, -1.0,  0.0,  0.0,  0.0])  # -v1, -1, 0, 0, 0
    a1_hi = np.array([-2.0, -1.0,  0.0,  0.0,  0.0])
    b1_lo = b1_hi = -200.0

    # (2) Milho: 240 - (v2*x2 + y2) <= 0, com v2 ∈ [2.4,3.6]  ⇒  -v2 ∈ [-3.6, -2.4]
    a2_lo = np.array([ 0.0,  0.0, -3.6, -1.0,  0.0])  # 0, 0, -v2, -1, 0
    a2_hi = np.array([ 0.0,  0.0, -2.4, -1.0,  0.0])
    b2_lo = b2_hi = -240.0

    # (3) Cana: 6000 - v3*x3 <= 0, com v3 ∈ [16,24]  ⇒  -v3 ∈ [-24, -16]
    a3_lo = np.array([ 0.0,  0.0,  0.0,  0.0, -24.0]) # 0, 0, 0, 0, -v3
    a3_hi = np.array([ 0.0,  0.0,  0.0,  0.0, -16.0])
    b3_lo = b3_hi = -6000.0

    c1 = LPIntervalConstraint(a1_lo, a1_hi, b1_lo, b1_hi)  # Trigo
    c2 = LPIntervalConstraint(a2_lo, a2_hi, b2_lo, b2_hi)  # Milho
    c3 = LPIntervalConstraint(a3_lo, a3_hi, b3_lo, b3_hi)  # Cana

    constraints = [c1, c2, c3]

    calc = OPUUHardness(constraints, weights=np.array([1/3, 1/3, 1/3]))

    # Grade de (x1,y1)
    x1_values = np.linspace(0, 200, 40)   # até 200 acres trigo
    y1_values = np.linspace(0, 200, 40)   # até 200 toneladas compradas
    X, Y = np.meshgrid(x1_values, y1_values)

    Z = np.zeros_like(X)

    # Fixar milho e cana em valores razoáveis
    x2, y2, x3 = 50, 30, 300

    for i in range(X.shape[0]):
        for j in range(X.shape[1]):
            x = np.array([X[i,j], Y[i,j], x2, y2, x3])
            try:
                res = calc.hardness(x, mode="weighted")
                Z[i,j] = res["eta"]
            except Exception:
                Z[i,j] = np.nan  # pontos inviáveis ou degenerados

    plt.figure(figsize=(8,6))
    sc = plt.scatter(X, Y, c=Z, cmap="viridis", s=60, edgecolor="k")
    plt.colorbar(sc, label="Hardness η(x)")
    plt.xlabel("Trigo plantado (acres)")
    plt.ylabel("Trigo comprado (ton)")
    plt.title("Trade-off Plantar vs Comprar Trigo — Hardness da Solução")
    plt.show()

def farmer_problem():
    # Variáveis na ordem: [x1, y1, x2, y2, x3]
    # Defina uma solução candidata (ex.: 100 acres trigo, 0 compra trigo, 50 acres milho,
    # 30 compra milho, 300 acres cana)
    x = np.array([100.0, 0.0, 50.0, 30.0, 300.0])

    # --------- Construção das 3 restrições com intervalos ---------

    # (1) Trigo: 200 - (v1*x1 + y1) <= 0, com v1 ∈ [2,3]  ⇒  -v1 ∈ [-3, -2]
    a1_lo = np.array([-3.0, -1.0,  0.0,  0.0,  0.0])  # -v1, -1, 0, 0, 0
    a1_hi = np.array([-2.0, -1.0,  0.0,  0.0,  0.0])
    b1_lo = b1_hi = -200.0

    # (2) Milho: 240 - (v2*x2 + y2) <= 0, com v2 ∈ [2.4,3.6]  ⇒  -v2 ∈ [-3.6, -2.4]
    a2_lo = np.array([ 0.0,  0.0, -3.6, -1.0,  0.0])  # 0, 0, -v2, -1, 0
    a2_hi = np.array([ 0.0,  0.0, -2.4, -1.0,  0.0])
    b2_lo = b2_hi = -240.0

    # (3) Cana: 6000 - v3*x3 <= 0, com v3 ∈ [16,24]  ⇒  -v3 ∈ [-24, -16]
    a3_lo = np.array([ 0.0,  0.0,  0.0,  0.0, -24.0]) # 0, 0, 0, 0, -v3
    a3_hi = np.array([ 0.0,  0.0,  0.0,  0.0, -16.0])
    b3_lo = b3_hi = -6000.0

    c1 = LPIntervalConstraint(a1_lo, a1_hi, b1_lo, b1_hi)  # Trigo
    c2 = LPIntervalConstraint(a2_lo, a2_hi, b2_lo, b2_hi)  # Milho
    c3 = LPIntervalConstraint(a3_lo, a3_hi, b3_lo, b3_hi)  # Cana

    constraints = [c1, c2, c3]

    # Pesos p_j (importância das restrições) — aqui, iguais
    weights = np.array([1/3, 1/3, 1/3])

    calc = OPUUHardness(constraints, weights=weights)

    # ---------- Hardness por definição (soma ponderada por restrição) ----------
    res_w = calc.hardness(x, mode="weighted")  # usa η = Σ p_j * η_j
    print("Weighted hardness η(x):", res_w["eta"])
    print("  per-constraint η_j:", res_w["etas_per_constraint"])
    print("  brittleness β_j:", res_w["betas"])
    print("  weights p_j:", res_w["weights"])

    # ---------- Hardness agregado (S = Σ Z_j^+) ----------
    res_a = calc.hardness(x, mode="aggregated")  # usa S agregado (sem pesos)
    print("\nAggregated hardness η(x):", res_a["eta"])
    print("  Σ β_j:", res_a["beta_sum"])
    print("  π_j = P(Z_j ≤ 0):", res_a["pis"])

    # ---------- Interpretação rápida ----------
    # β_j > 0 indica que a restrição j pode ser violada no pior caso do intervalo.
    # η_j próximo de 1 indica proteção alta (violação rara/baixa), próximo de 0 indica baixa proteção.
    

def integer_program_example():
    """
    Programa com incerteza intervalar e variáveis de decisão INTEIRAS.

    Reusa as 3 restrições do farmer_problem (Trigo/Milho/Cana), mas agora as variáveis
    [x1, y1, x2, y2, x3] são contagens inteiras. Avalia e ranqueia candidatos inteiros pelo
    hardness η. A incerteza permanece nos coeficientes (uniformes contínuos), então o cálculo
    fechado é exatamente o mesmo — apenas exigimos integralidade de x.
    """
    # --------- Construção das 3 restrições com intervalos (idêntico ao farmer_problem) ---------

    # (1) Trigo: 200 - (v1*x1 + y1) <= 0, com v1 ∈ [2,3]  ⇒  -v1 ∈ [-3, -2]
    a1_lo = np.array([-3.0, -1.0,  0.0,  0.0,  0.0])  # -v1, -1, 0, 0, 0
    a1_hi = np.array([-2.0, -1.0,  0.0,  0.0,  0.0])
    b1_lo = b1_hi = -200.0

    # (2) Milho: 240 - (v2*x2 + y2) <= 0, com v2 ∈ [2.4,3.6]  ⇒  -v2 ∈ [-3.6, -2.4]
    a2_lo = np.array([ 0.0,  0.0, -3.6, -1.0,  0.0])  # 0, 0, -v2, -1, 0
    a2_hi = np.array([ 0.0,  0.0, -2.4, -1.0,  0.0])
    b2_lo = b2_hi = -240.0

    # (3) Cana: 6000 - v3*x3 <= 0, com v3 ∈ [16,24]  ⇒  -v3 ∈ [-24, -16]
    a3_lo = np.array([ 0.0,  0.0,  0.0,  0.0, -24.0]) # 0, 0, 0, 0, -v3
    a3_hi = np.array([ 0.0,  0.0,  0.0,  0.0, -16.0])
    b3_lo = b3_hi = -6000.0

    c1 = LPIntervalConstraint(a1_lo, a1_hi, b1_lo, b1_hi)  # Trigo
    c2 = LPIntervalConstraint(a2_lo, a2_hi, b2_lo, b2_hi)  # Milho
    c3 = LPIntervalConstraint(a3_lo, a3_hi, b3_lo, b3_hi)  # Cana

    calc = OPUUHardness([c1, c2, c3], weights=np.array([1/3, 1/3, 1/3]))

    # --------- Candidatos inteiros [x1, y1, x2, y2, x3] ---------
    candidatos = {
        "agressivo":     np.array([70,   0,  70,   0, 350]),
        "balanceado":    np.array([80,  10,  80,  20, 320]),
        "conservador":   np.array([90,  20, 100,  40, 300]),
    }

    print("Comparação de soluções inteiras (ranqueadas por hardness η, maior = mais robusta):\n")
    rows = calc.compare_solutions(
        list(candidatos.values()),
        mode="weighted",
        labels=list(candidatos.keys()),
        require_integer=True,
    )
    for rank, r in enumerate(rows, start=1):
        betas = np.asarray(r["betas"])
        print(f"  #{rank}  {r['label']:<12s}  η = {r['eta']:.4f}   β_j = {np.round(betas, 2)}")

    # --------- Guardrail: solução não inteira é rejeitada ---------
    print("\nGuardrail de integralidade:")
    try:
        calc.hardness_integer(np.array([80.5, 10, 80, 20, 320]))
    except ValueError as e:
        print("  hardness_integer rejeitou solução não inteira:", e)


def microgrid_sizing_problem():
    """
    Estudo de caso: dimensionamento (*sizing*) robusto de uma microrrede sob incerteza
    intervalar na *disponibilidade* (fator de capacidade) das fontes renováveis.

    Decisão ``x = [x_s, x_w, x_d, x_b]``: capacidade (MW) de solar, eólica, diesel e
    bateria. Diesel e bateria formam um *backbone firme já existente* (3 MW de gerador +
    1 MW de bateria), fixo em todos os candidatos — coeficiente determinístico ``-1``, de
    largura nula, dobrado como offset; o gerador é limitado por emissões/espaço e sozinho
    não cobre os picos. A decisão de dimensionamento é, portanto, a *expansão renovável*
    (solar vs. eólica vs. mistura). A disponibilidade por MW das renováveis é incerta e
    *multiplica* a variável de decisão — a mesma estrutura "rendimento × área" do
    ``farmer_problem`` —, o que preserva a forma fechada (soma de uniformes / Irwin–Hall
    generalizada).

    Duas restrições de *adequação de recursos* em períodos críticos distintos (regimes
    renováveis diferentes), no formato ``≤ 0`` com coeficientes negados:
        ``D - (v_s x_s + v_w x_w + x_d + x_b) <= 0``.

    Retorna um dict com as restrições, a calculadora ``OPUUHardness``, os arranjos
    intervalares (``lb_A/ub_A/lb_b/ub_b``) para os baselines/amostragem, planos candidatos
    nomeados, custos e metadados.

    ATENÇÃO, instância ILUSTRATIVA: os números foram fixados por busca até a ordenação de η
    coincidir com a robustez realizada e a brittleness errar o topo. Ela serve para mostrar a
    conta passo a passo, não como evidência de que η decide melhor: entre 1000 vizinhas
    sorteadas (cada parâmetro × U(0,8; 1,2)) o padrão se repete em cerca de 45%. A evidência
    está em ``experiments/case_microgrid_sites.py`` (48 locais, dado público da NASA, regra
    declarada antes do resultado).
    """
    var_names = ["solar", "wind", "diesel", "battery"]
    # períodos críticos de adequação: (demanda D [MW], CF solar [intervalo], CF eólica)
    periods = [
        dict(name="summer_afternoon_peak", D=14.0, vs=(0.10, 0.35), vw=(0.10, 0.40)),
        dict(name="winter_evening_peak",   D=12.0, vs=(0.00, 0.08), vw=(0.25, 0.60)),
    ]
    constraints: List[LPIntervalConstraint] = []
    lb_A: List[np.ndarray] = []
    ub_A: List[np.ndarray] = []
    lb_b: List[float] = []
    ub_b: List[float] = []
    for p in periods:
        (vs_lo, vs_hi), (vw_lo, vw_hi), D = p["vs"], p["vw"], float(p["D"])
        # CF alto ⇒ coeficiente negado mais negativo; diesel/bateria firmes (coef -1, largura 0)
        a_lo = np.array([-vs_hi, -vw_hi, -1.0, -1.0])
        a_hi = np.array([-vs_lo, -vw_lo, -1.0, -1.0])
        constraints.append(LPIntervalConstraint(a_lo, a_hi, -D, -D))
        lb_A.append(a_lo); ub_A.append(a_hi); lb_b.append(-D); ub_b.append(-D)

    weights = np.array([0.5, 0.5])               # adequação igualmente importante nos dois períodos
    calc = OPUUHardness(constraints, weights=weights)
    cost = np.array([1.0, 1.1, 1.3, 1.6])        # capex normalizado por MW (proxy)
    # planos candidatos (MW): mesmo backbone firme [.,.,3,1]; expansão renovável distinta,
    # de custo aproximadamente igual (~50-56), varrendo o espectro só-solar -> só-eólica.
    plans = {
        "solar_only":  np.array([45.0,  0.0, 3.0, 1.0]),
        "solar_heavy": np.array([38.0,  8.0, 3.0, 1.0]),
        "diversified": np.array([21.0, 27.0, 3.0, 1.0]),
        "wind_heavy":  np.array([ 8.0, 38.0, 3.0, 1.0]),
        "wind_only":   np.array([ 0.0, 45.0, 3.0, 1.0]),
    }
    return dict(
        var_names=var_names, periods=periods, constraints=constraints, calc=calc,
        weights=weights, cost=cost, plans=plans,
        lb_A=np.array(lb_A), ub_A=np.array(ub_A),
        lb_b=np.array(lb_b), ub_b=np.array(ub_b),
    )


def microgrid_isocost_plans(budget: float = 50.0, n_plans: int = 7) -> Dict[str, np.ndarray]:
    """Fronteira iso-custo para o estudo de microrrede (R1; árbitro Major 7).

    Os cinco planos originais tinham custos 50.5–56.2 (≈11% de dispersão) e o ranking
    de robustez realizada coincidia com o ranking de custo — um experimento assim não
    separa η de "gastou mais, mais robusto". Esta fronteira fixa o custo de capital
    EXATAMENTE em ``budget`` por construção: o backbone firme [diesel=3, bateria=1]
    custa 3·1.3 + 1·1.6 = 5.5; o orçamento renovável Cr = budget − 5.5 é varrido pela
    fração solar s ∈ [0, 1] com

        x_solar = s·Cr/1.0,   x_eólica = (1−s)·Cr/1.1
        ⇒ custo = s·Cr + (1−s)·Cr + 5.5 = budget   (exato, capacidades contínuas).

    Sobre a fronteira, o ranking por custo é constante (formalmente "não-ordenador",
    o mesmo tratamento de degenerescência dado ao NVDIC) e qualquer separação entre
    planos vem da estrutura de incerteza — o único desenho defensável para o estudo.
    """
    cost = np.array([1.0, 1.1, 1.3, 1.6])
    backbone = np.array([3.0, 1.0])           # [diesel, bateria], fixo
    cr = float(budget - cost[2:] @ backbone)  # orçamento renovável
    if cr <= 0:
        raise ValueError(f"budget {budget} não cobre o backbone (custo 5.5).")
    plans: Dict[str, np.ndarray] = {}
    for s in np.linspace(0.0, 1.0, n_plans):
        x = np.array([s * cr / cost[0], (1.0 - s) * cr / cost[1], backbone[0], backbone[1]])
        plans[f"share_solar_{s:.2f}"] = np.round(x, 6)
    return plans


if __name__ == "__main__":
    # farmer_problem()
    # plantation_vs_aquisition()
    integer_program_example()
