# 10 — Characterization of the normalization (paper Theorem `thm:axioms`; R4)

> **Statement.** On the domain
> $\mathcal D=\{(P,\beta):\beta>0,\ P\ \text{compactly supported Borel law on }(-\infty,\beta]\}$,
> the hardness score $\eta(P,\beta)=1-\mathbb{E}_P[Z^+]/\beta$ is the **unique** functional
> satisfying
> - **(A1) Calibration:** $h\in[0,1]$; $h=1\iff P(Z>0)=0$; $h(\delta_\beta,\beta)=0$;
> - **(A2) Scale invariance:** $h(P\circ S_c^{-1},c\beta)=h(P,\beta)$, $c>0$, $S_c(z)=cz$;
> - **(A3) Mixture affinity:** $h(\lambda P+(1-\lambda)Q,\beta)=\lambda h(P,\beta)+(1-\lambda)h(Q,\beta)$
>   at common $\beta$;
> - **(A4) Severity proportionality:** $h(P\circ S_c^{-1},\beta)=1-c(1-h(P,\beta))$, $c\in(0,1]$;
>
> together with continuity under weak convergence at uniformly bounded supports.

E3 counterpart: none planned (the proof is elementary; mechanization would need a measure-theory
layer the interface does not have). Numerical gate: `check_axioms` in `check_proofs.py`.

## Why the two-argument domain

The functional is axiomatized on the **pair** (law, declared worst case) — exactly what the
implementation evaluates (`build_distribution` produces the law; `beta` comes from the box).
This is forced, not cosmetic: normalizing each law by **its own** essential supremum is *not*
mixture-affine. Witness: $P=\delta_\beta$ and $Q=\delta_{\beta/2}$ score $0$ each under own-sup
normalization, but their $\tfrac12$-mixture has $\mathbb{E}[Z^+]=\tfrac34\beta$ and own sup
$\beta$, scoring $\tfrac14\ne0$. Paper Remark `rem:axioms-local` records this; it is the formal
reason the denominator is constraint-local ($\beta_j$ per constraint; the aggregated variant
declares $B=\sum_j\beta_j$).

## Proof

**η satisfies the axioms.** (A1) $0\le\mathbb{E}[Z^+]\le\beta$ on $\mathcal D$;
$\mathbb{E}[Z^+]=0\iff P(Z>0)=0$; $\mathbb{E}_{\delta_\beta}[Z^+]=\beta$. (A2)
$\mathbb{E}[(cZ)^+]=c\,\mathbb{E}[Z^+]$ against $c\beta$. (A3) $P\mapsto\mathbb{E}_P[Z^+]$ is
affine; the denominator is fixed. (A4) the numerator scales by $c$, the denominator does not.
Continuity: $z\mapsto z^+$ is bounded continuous on $[-M,\beta]$.

**Uniqueness.** Fix $\beta>0$.

1. **Diracs.** $t\le0$: (A1) forces $h(\delta_t,\beta)=1$. $t\in(0,\beta]$: (A4) applied to
   $\delta_\beta$ with $c=t/\beta$ gives $h(\delta_t,\beta)=1-\frac t\beta(1-h(\delta_\beta,\beta))
   =1-t/\beta$ using (A1)'s endpoint. So $h=\eta$ on Diracs.
2. **Finitely supported laws.** Iterate (A3):
   $h(\sum_i\lambda_i\delta_{t_i},\beta)=\sum_i\lambda_i h(\delta_{t_i},\beta)
   =1-\sum_i\lambda_i t_i^+/\beta$.
3. **General laws.** Empirical measures of $P$ converge weakly on the common support
   $[-M,\beta]$; continuity + step 2 transfer the identity. $\blacksquare$

**Independence remarks.** $h=1-\mathbb{E}[(Z^+/\beta)^2]$ satisfies (A1)–(A3) + continuity but
not (A4) (deficit scales by $c^2$), so (A4) is not redundant; (A3) is what excludes the
quantile- and worst-case-type scores. **(A2) is implied** by (A1)+(A3)+(A4)+continuity (the
uniqueness proof never invokes it and the unique solution satisfies it); it is retained as a
transparent consistency requirement, not an independent axiom. The quantile score fails (A1)
*and* (A3), so no single axiom drop admits it.

## Separation table (paper Table `tab:axioms`)

| score | fails | witness |
|---|---|---|
| worst-case brittleness | (A3) | mix $\delta_\beta,\delta_0$ at $\tfrac12$: sup of mixture is still $\beta$ → score $0$, affine value $\tfrac12$ |
| chance $(1-\varepsilon)$-quantile | (A3), (A1) | same mixture: $q_{1-\varepsilon}=\beta$ for $\varepsilon<\tfrac12$; the zero of a *quantile* ≠ strong feasibility (mass below the $(1-\varepsilon)$ level is invisible) |
| CVaR$_\alpha$ of $Z^+$ | (A3) | mixture-concave (min of affine functionals), not affine; it satisfies (A1)/(A2)/(A4) — CVaR$_\alpha(Z^+)\ge\mathbb E[Z^+]>0$ whenever $P(Z>0)>0$, so its zero does characterize strong feasibility |
| NVDIC | (A1), (A3), (A4) | $0$ for every midpoint-feasible solution |
| RRF | (A1) | unbounded radius; depends on no violation law (A3/A4 vacuous) |
| $\Gamma$-protection | (A1) | unbounded budget; measure-free |
| feasibility label | (A3), (A4) | mix $\delta_\beta,\delta_0$ at $\lambda=\tfrac14$: mixture is "weak" ($\tfrac12$ rescaled) $\ne$ affine value $\tfrac34$ (note: at $\lambda=\tfrac12$ the label coincides with the average — the witness needs $\lambda\ne\tfrac12$) |

## What `check_axioms` verifies numerically (engine-level, not arithmetic)

- **(A3) on the engine:** two interval constraints built to share the same $\beta$ (same upper
  endpoints, different shapes); the coin-flip mixture's $\eta$ computed from
  $\mathbb{E}_{\text{mix}}[Z^+]=\lambda\mathbb{E}_P+( 1-\lambda)\mathbb{E}_Q$ (closed form per
  branch) must equal $\lambda\eta_P+(1-\lambda)\eta_Q$, and both must match a Monte-Carlo
  mixture estimate.
- **(A4) on the engine:** scaling the half-widths and midpoint of the violation by $c$ while
  re-declaring the same $\beta$ multiplies $1-\eta$ by $c$ (via the MVI identity).
- **Counterexample inequalities:** the brittleness and quantile mixture witnesses evaluated
  numerically (max and `np.quantile` are not affine on the witness pair).

(A2) is already exercised by `check_affine_invariance` (proof 04).
