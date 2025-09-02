import numpy as np
from typing import Optional, Dict, List, Tuple


# ========= Núcleo: Hardness de uma solução =========

def compute_hardness_from_violations(
    violations: np.ndarray,
    alpha_grid: Optional[np.ndarray] = None,
) -> Dict[str, np.ndarray]:
    """
    Calcular o Hardness η(x) a partir de uma matriz de violações g_j(x, v_k).

    Parâmetros
    ----------
    violations : np.ndarray
        Array (N_scenarios, m_constraints) com g_j(x, v_k).
        Por convenção: g <= 0 indica sem violação; g > 0 indica violação.
    alpha_grid : np.ndarray, opcional
        Malha de alphas em [0, 1] para integrar Π_β(x, α). Padrão: 1001 pontos.

    Retorno
    -------
    dict com:
      - "hardness": η(x) em array escalar
      - "beta_S_plus": β_S⁺(x) em array escalar
      - "alpha": α usados
      - "pi": Π̂_β(x, α) para cada α
      - "scenario_violation_sum": soma de violações por cenário
      - "beta_per_constraint": β_j por restrição
    """
    if violations.ndim != 2:
        raise ValueError("violations deve ter shape (N_scenarios, m_constraints).")

    pos = np.maximum(violations, 0.0)
    beta_per_constraint = pos.max(axis=0)
    beta_S_plus = float(beta_per_constraint.sum())
    scenario_violation_sum = pos.sum(axis=1)

    if beta_S_plus == 0.0:
        alpha = np.array([0.0, 1.0])
        pi = np.ones_like(alpha)
        hardness = 1.0
        return dict(
            hardness=np.array(hardness, ndmin=1),
            beta_S_plus=np.array(beta_S_plus, ndmin=1),
            alpha=alpha,
            pi=pi,
            scenario_violation_sum=scenario_violation_sum,
            beta_per_constraint=beta_per_constraint,
        )

    if alpha_grid is None:
        alpha = np.linspace(0.0, 1.0, 1001)
    else:
        if np.any(alpha_grid < 0) or np.any(alpha_grid > 1):
            raise ValueError("alpha_grid deve estar em [0, 1].")
        alpha = np.sort(alpha_grid)

    thresh = np.outer(alpha, np.array([beta_S_plus]))   # (A, 1)
    scen_sum = scenario_violation_sum[None, :]          # (1, N)
    pi = (thresh >= scen_sum).mean(axis=1)

    hardness = float(np.trapezoid(pi, alpha))

    return dict(
        hardness=np.array(hardness, ndmin=1),
        beta_S_plus=np.array(beta_S_plus, ndmin=1),
        alpha=alpha,
        pi=pi,
        scenario_violation_sum=scenario_violation_sum,
        beta_per_constraint=beta_per_constraint,
    )


# ========= Bootstrap: IC para uma solução =========

def bootstrap_hardness(
    violations: np.ndarray,
    n_boot: int = 2000,
    alpha_grid: Optional[np.ndarray] = None,
    random_state: Optional[int] = None,
    ci: float = 0.95,
) -> Dict[str, float]:
    """
    Estimar IC por bootstrap para o Hardness de uma solução.

    Parâmetros
    ----------
    violations : np.ndarray
        (N_scenarios, m_constraints) com as violações g_j(x, v_k).
    n_boot : int
        Número de reamostragens bootstrap.
    alpha_grid : np.ndarray, opcional
        Malha de α em [0,1]. Padrão herdado de compute_hardness_from_violations.
    random_state : int, opcional
        Semente para reprodutibilidade.
    ci : float
        Nível do intervalo de confiança (ex.: 0.95 para IC95%).

    Retorno
    -------
    dict com:
      - "hardness_hat": estimativa pontual η(x) usando todos cenários
      - "ci_lower": limite inferior do IC
      - "ci_upper": limite superior do IC
      - "beta_S_plus": β_S⁺(x) estimado no conjunto completo
    """
    rng = np.random.default_rng(random_state)
    base = compute_hardness_from_violations(violations, alpha_grid)
    eta_hat = np.asarray(base["hardness"]).item()
    beta_S_plus = np.asarray(base["beta_S_plus"]).item()

    N = violations.shape[0]
    stats = np.empty(n_boot, dtype=float)

    for b in range(n_boot):
        idx = rng.integers(low=0, high=N, size=N, endpoint=False)
        boot_viol = violations[idx, :]
        stats[b] = np.asarray(
            compute_hardness_from_violations(boot_viol, alpha_grid)["hardness"]
        ).item()

    alpha_tail = (1.0 - ci) / 2.0
    lo = float(np.quantile(stats, alpha_tail))
    hi = float(np.quantile(stats, 1.0 - alpha_tail))

    return dict(
        hardness_hat=eta_hat,
        ci_lower=lo,
        ci_upper=hi,
        beta_S_plus=beta_S_plus,
    )


# ========= Lote: comparar várias soluções (3D) =========

def compute_hardness_batch(
    violations_3d: np.ndarray,
    alpha_grid: Optional[np.ndarray] = None,
    bootstrap: bool = False,
    n_boot: int = 2000,
    random_state: Optional[int] = None,
    ci: float = 0.95,
    labels: Optional[List[str]] = None,
) -> List[Dict[str, object]]:
    """
    Calcular Hardness (e opcionalmente IC bootstrap) para várias soluções em lote.

    Parâmetros
    ----------
    violations_3d : np.ndarray
        Tensor (n_solutions, N_scenarios, m_constraints).
    alpha_grid : np.ndarray, opcional
        Malha de α em [0, 1].
    bootstrap : bool
        Sinalizar cálculo de IC por bootstrap.
    n_boot : int
        Número de reamostragens quando bootstrap=True.
    random_state : int, opcional
        Semente do gerador de números aleatórios.
    ci : float
        Nível do IC no bootstrap.
    labels : List[str], opcional
        Rótulos das soluções. Padrão: "sol_0", "sol_1", ...

    Retorno
    -------
    Lista de dicionários com chaves:
      - "label", "hardness", "beta_S_plus",
        e, se bootstrap=True: "ci_lower", "ci_upper".
    """
    if violations_3d.ndim != 3:
        raise ValueError("violations_3d deve ter shape (n_solutions, N_scenarios, m_constraints).")

    n_solutions = violations_3d.shape[0]
    if labels is None:
        labels = [f"sol_{i}" for i in range(n_solutions)]
    elif len(labels) != n_solutions:
        raise ValueError("labels deve ter o mesmo comprimento de n_solutions.")

    out: List[Dict[str, object]] = []
    for i in range(n_solutions):
        v = violations_3d[i]
        base = compute_hardness_from_violations(v, alpha_grid)
        row = {
            "label": labels[i],
            "hardness": np.asarray(base["hardness"]).item(),
            "beta_S_plus": np.asarray(base["beta_S_plus"]).item(),
        }
        if bootstrap:
            bs = bootstrap_hardness(
                v, n_boot=n_boot, alpha_grid=alpha_grid,
                random_state=None if random_state is None else (random_state + i),
                ci=ci,
            )
            row.update(ci_lower=float(bs["ci_lower"]), ci_upper=float(bs["ci_upper"]))
        out.append(row)
    return out


# ========= Exemplo mínimo de uso =========
if __name__ == "__main__":
    # Definir 2 soluções, 5 cenários, 2 restrições
    solA = np.array([
        [ 0.2, -0.1],
        [ 0.0,  0.0],
        [ 0.5,  0.1],
        [-0.3,  0.0],
        [ 0.1,  0.4],
    ])
    solB = np.array([
        [ 0.0,  0.0],
        [ 0.1,  0.0],
        [ 0.2,  0.0],
        [ 0.0,  0.1],
        [ 0.0,  0.2],
    ])
    violations_3d = np.stack([solA, solB], axis=0)

    # Comparar soluções com IC95% por bootstrap
    results = compute_hardness_batch(
        violations_3d,
        bootstrap=True,
        n_boot=2000,
        random_state=42,
        labels=["A", "B"],
    )

    # Exibir resultados
    for r in results:
        if "ci_lower" in r:
            print(f"{r['label']}: η={r['hardness']:.4f}  "
                  f"[{r['ci_lower']:.4f}, {r['ci_upper']:.4f}]  "
                  f"β_S⁺={r['beta_S_plus']:.4f}")
        else:
            print(f"{r['label']}: η={r['hardness']:.4f}  β_S⁺={r['beta_S_plus']:.4f}")
