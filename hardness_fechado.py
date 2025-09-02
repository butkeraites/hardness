from __future__ import annotations
from dataclasses import dataclass
from typing import List, Optional, Dict, Tuple
import itertools as it
import math
import numpy as np


def powerset_indices(n: int):
    for r in range(n + 1):
        for comb in it.combinations(range(n), r):
            yield comb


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
        self.K = int(self.r.size)
        self.L = float(self.l.sum())
        self.R = float(np.prod(self.r))
        # Pré-computa τ_J e sinais
        self._tau = []
        self._sign = []
        for J in powerset_indices(self.K):
            self._tau.append(self.L + float(self.r[list(J)].sum()) if J else self.L)
            self._sign.append(-1.0 if (len(J) % 2 == 1) else 1.0)
        self._tau = np.array(self._tau)
        self._sign = np.array(self._sign)

    def F(self, t: float) -> float:
        pos = np.maximum(t - self._tau, 0.0)
        num = float((self._sign * (pos ** self.K)).sum())
        val = num / (math.factorial(self.K) * self.R)
        return min(max(val, 0.0), 1.0)


    def integral_F_0_T(self, T: float) -> float:
        """
        Integral correta: ∫_0^T F_Z(t) dt
        = 1/(K! R (K+1)) * sum_J (-1)^{|J|} ( [T-τ_J]_+^{K+1} - [ -τ_J ]_+^{K+1} ).
        """
        pos_T = np.maximum(T - self._tau, 0.0)
        pos_0 = np.maximum(- self._tau, 0.0)
        num = float((self._sign * (pos_T ** (self.K + 1) - pos_0 ** (self.K + 1))).sum())
        val = num / (math.factorial(self.K) * self.R * (self.K + 1))
        # proteção numérica
        return max(val, 0.0)



    def pi_at_zero(self) -> float:
        return self.F(0.0)

    def params(self) -> Tuple[float, np.ndarray, int, float]:
        """Retorna (L, r, K, R)."""
        return self.L, self.r.copy(), self.K, self.R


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

        # Caso sem termos aleatórios: Z_j é determinístico -> tratar à parte
        if len(r_rand) == 0:
            # Z_j ≡ L_const; então F_Z é degenera, π = 1_{L_const<=0}, β = max(L_const - b_lo? já está embutido acima}
            # Para manter a API: crie um termo aleatório "de mentira" com r=1 e inclua todo offset em l
            l_rand = [offset_const]
            r_rand = [1.0]

        # injeta o offset constante no primeiro termo aleatório
        l_rand[0] += offset_const

        l_vec = np.array(l_rand, dtype=float)
        r_vec = np.array(r_rand, dtype=float)

        gus = GeneralizedUniformSum(l=l_vec, r=r_vec)

        # Brittleness sup Z_j = sum q_i - b_lo (Já está correto)
        beta_sup = float(q.sum() - self.b_lo)
        beta_j = max(beta_sup, 0.0)

        L, r_params, K, R = gus.params()
        info = dict(
            p=p, q=q, L=L, r=r_params, K=K, R=R,
            beta_sup=beta_sup, beta=beta_j
        )
        return gus, info



@dataclass
class OPUUHardness:
    constraints: List[LPIntervalConstraint]
    weights: Optional[np.ndarray] = None  # para mode="weighted"

    def _build_all(self, x: np.ndarray):
        m = len(self.constraints)
        dists: List[GeneralizedUniformSum] = []
        infos: List[Dict] = []
        pis = np.zeros(m)
        betas = np.zeros(m)
        Ls: List[float] = []
        rs: List[np.ndarray] = []
        Ks: List[int] = []
        Rs: List[float] = []

        for cj in self.constraints:
            gus, info = cj.build_distribution(x)
            dists.append(gus)
            infos.append(info)
            pis[len(Ls)] = gus.pi_at_zero()
            betas[len(Ls)] = info["beta"]
            Ls.append(info["L"])
            rs.append(info["r"])
            Ks.append(info["K"])
            Rs.append(info["R"])

        return dict(dists=dists, infos=infos, pis=pis, betas=betas, Ls=Ls, rs=rs, Ks=Ks, Rs=Rs)

    # ---------- Modo "weighted" ----------
    def hardness_weighted(self, x: np.ndarray, weights: Optional[np.ndarray] = None) -> Dict:
        cache = self._build_all(x)
        betas = cache["betas"]
        dists = cache["dists"]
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
                etas_j[j] = dists[j].integral_F_0_T(beta_j) / beta_j

        return dict(
            mode="weighted",
            eta=float((w * etas_j).sum()),
            etas_per_constraint=etas_j,
            betas=betas,
            weights=w,
            details=cache
        )

    # ---------- Modo "aggregated" ----------
    def hardness_aggregated(self, x: np.ndarray) -> Dict:
        """
        Usa a fórmula fechada da CDF de S = \sum_j Z_j^+ para calcular \int_0^{B} F_S(t) dt,
        com B = \sum_j β_j. Vide dedução no texto.
        """
        cache = self._build_all(x)
        pis = cache["pis"]
        betas = cache["betas"]
        Ls = cache["Ls"]
        rs = cache["rs"]
        Ks = cache["Ks"]
        Rs = cache["Rs"]

        B = float(betas.sum())
        if B == 0.0:
            return dict(mode="aggregated", eta=1.0, beta_sum=0.0, pis=pis, details=cache)

        m = len(self.constraints)

        # Termo atômico (todos Z_j^+=0)
        integral_FS = float(np.prod(pis)) * B

        # Percorre subconjuntos Bset não vazios
        idx = list(range(m))
        for r_sz in range(1, m + 1):
            for Bset in it.combinations(idx, r_sz):
                notB = [j for j in idx if j not in Bset]
                prefactor = float(np.prod(pis[notB])) if notB else 1.0

                # Para cada j em Bset, vamos iterar sobre J_j ⊆ {1,...,K_j}
                lists_J = [list(powerset_indices(Ks[j])) for j in Bset]
                for Js_tuple in it.product(*lists_J):
                    sign_prod = 1.0
                    denom_prodR = 1.0
                    Ksum = 0
                    shift_sum = 0.0
                    for j, Jj in zip(Bset, Js_tuple):
                        sign_prod *= (-1.0) ** (len(Jj))
                        denom_prodR *= Rs[j]
                        Ksum += Ks[j]
                        # τ_{j,J_j} = L_j + sum_{k∈J_j} r_{j,k}
                        shift_sum += Ls[j] + float(rs[j][list(Jj)].sum()) if len(Jj) > 0 else Ls[j]

                    # contribuição da integral: [B - shift_sum]_+^{Ksum+1} / Γ(Ksum+2)
                    val = max(B - shift_sum, 0.0)
                    if val > 0.0:
                        integral_FS += prefactor * (sign_prod / denom_prodR) * (val ** (Ksum + 1)) / math.gamma(Ksum + 2)

        eta = float(integral_FS / B)
        return dict(
            mode="aggregated",
            eta=eta,
            beta_sum=B,
            pis=pis,
            betas=betas,
            details=cache
        )

    def hardness(self, x: np.ndarray, mode: str = "weighted", weights: Optional[np.ndarray] = None) -> Dict:
        """
        Interface única:
          - mode="weighted": definição somando por restrição (requer pesos).
          - mode="aggregated": usa S = sum Z_j^+ (não requer pesos).
        """
        if mode == "weighted":
            return self.hardness_weighted(x, weights=weights)
        elif mode == "aggregated":
            return self.hardness_aggregated(x)
        else:
            raise ValueError('mode deve ser "weighted" ou "aggregated".')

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
    

if __name__ == "__main__":
    # farmer_problem()
    plantation_vs_aquisition()
