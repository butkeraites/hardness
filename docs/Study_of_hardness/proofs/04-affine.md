# 04 — Proposition: affine invariance (E2-S05)

**Backlog:** E2-S05. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`, `02-recovery.md` (Lemma 0, MVI).
**Mechanized by:** E3-S12 (`formal/Theorems/Affine.agda`).

The AC asks *which* affine maps preserve η and why. The answer is sharp: **η is invariant
under positive scalings of the constraint data and under positive rescalings of the variables,
but NOT under translations.** The normalization by brittleness is exactly what buys the scale
invariance (the "dimensionless comparability" the paper advertises), and exactly what *denies*
translation invariance (shifting changes feasibility).

---

## Theorem (Affine invariance)

Fix $\vec x\ge 0$. Let $Z_j$, $\beta_j$, $\eta_j$ be as in `00-model.md`.

**(a) Per-constraint positive scaling.** For any $\lambda_j>0$, replacing constraint $j$'s data
$(\underline a_{j\cdot},\overline a_{j\cdot},\underline b_j,\overline b_j)$ by
$(\lambda_j\underline a_{j\cdot},\lambda_j\overline a_{j\cdot},\lambda_j\underline b_j,\lambda_j\overline b_j)$
leaves $\eta_j$ unchanged. Hence the **weighted** hardness $\eta=\sum_j p_j\eta_j$ is invariant
under independent positive per-constraint scaling.

**(b) Variable rescaling.** For any $\gamma_i>0$, the joint reparameterization
$x_i\mapsto\gamma_i x_i,\ \ \underline a_{ji}\mapsto\underline a_{ji}/\gamma_i,\ \ \overline a_{ji}\mapsto\overline a_{ji}/\gamma_i$
leaves every $Z_j$ pointwise unchanged, hence preserves $\eta$ in both modes.

**(c) Aggregated form.** The **aggregated** hardness is invariant under *uniform* positive
scaling (all $\lambda_j=\lambda>0$) but **not** under non-uniform scaling.

**(d) No translation invariance.** Shifting a constraint by a constant
$c\ne 0$ (i.e. $b_j\mapsto b_j-c$, so $Z_j\mapsto Z_j+c$) changes $\eta_j$ in general.

---

## Proof

### (a) Positive scaling preserves $\eta_j$

Under $\lambda:=\lambda_j>0$, every coefficient interval scales by $\lambda$, so the violation
scales pointwise: $Z_j\mapsto \lambda Z_j$ (each $a_{ji}x_i\mapsto\lambda a_{ji}x_i$, $b_j\mapsto\lambda b_j$).
Since $\lambda>0$, the interval orientation is preserved (uniform stays uniform on the scaled
interval) and:
- $\widehat\beta_j=\sup Z_j\mapsto\sup(\lambda Z_j)=\lambda\,\widehat\beta_j$, so $\beta_j\mapsto\lambda\beta_j$;
- $(\lambda Z_j)^+=\lambda Z_j^+$, so $\mathbb{E}[(\lambda Z_j)^+]=\lambda\,\mathbb{E}[Z_j^+]$.

By the mean-violation identity (MVI), for $\beta_j>0$,
$$\eta_j\ \longmapsto\ 1-\frac{\lambda\,\mathbb{E}[Z_j^+]}{\lambda\,\beta_j}=1-\frac{\mathbb{E}[Z_j^+]}{\beta_j}=\eta_j.$$
For $\beta_j=0$ the scaled $\widehat\beta_j$ is still $\le 0$, so $\eta_j=1$ both before and after.
Either way $\eta_j$ is unchanged; weighting by the fixed $p\in\Delta^{m-1}$ gives weighted-$\eta$
invariance. $\qquad\square$

> This is the property that makes η **dimensionless**: rescaling constraint $j$ from tons to
> kilograms ($\lambda=1000$) does not move $\eta_j$. The $1/\beta_j$ normalization is precisely
> what cancels the scale.

### (b) Variable rescaling preserves $Z_j$

With $\gamma_i>0$, the binding product is unchanged term by term:
$\overline a_{ji}/\gamma_i\cdot(\gamma_i x_i)=\overline a_{ji}x_i$, and the uniform law of
$a_{ji}/\gamma_i$ on $[\underline a_{ji}/\gamma_i,\overline a_{ji}/\gamma_i]$ pushes forward to the
same law for $(a_{ji}/\gamma_i)(\gamma_i x_i)$ as $a_{ji}x_i$ had. So $Z_j$ is identical as a
random variable, hence $\beta_j$, $\mathbb{E}[Z_j^+]$, and $\eta_j$ are unchanged — in both modes.
$\gamma_i>0$ is needed to keep $\gamma_i x_i\ge 0$ and the interval orientation. $\qquad\square$

### (c) Aggregated: uniform yes, non-uniform no

Under a *uniform* $\lambda>0$, every $Z_j\mapsto\lambda Z_j$, so $S=\sum_j Z_j^+\mapsto\lambda S$
and $B=\sum_j\beta_j\mapsto\lambda B$. With $F_{\lambda S}(t)=F_S(t/\lambda)$ and the substitution
$u=t/\lambda$,
$$\frac1{\lambda B}\int_0^{\lambda B}F_{\lambda S}(t)\,dt=\frac1{\lambda B}\int_0^{\lambda B}F_S(t/\lambda)\,dt=\frac1{\lambda B}\cdot\lambda\int_0^{B}F_S(u)\,du=\frac1B\int_0^B F_S(u)\,du,$$
so aggregated-$\eta$ is unchanged. **Non-uniform** scaling re-weights the constraints inside $S$
and $B$ (the relative magnitudes of the $Z_j^+$ change), which moves the value — exhibited
numerically: per-constraint $\lambda_j$ shifts aggregated-$\eta$ by $\sim2\times10^{-3}$ on a
random 3-constraint instance (`check_affine`, "non-uniform"). $\qquad\square$

### (d) Translations change $\eta$

Under $Z_j\mapsto Z_j+c$: $\widehat\beta_j\mapsto\widehat\beta_j+c$ and
$\mathbb{E}[(Z_j+c)^+]\ne\mathbb{E}[Z_j^+]+c$ in general (the kink at $0$ moves relative to the
law). For $\beta_j>0$ and the shifted brittleness positive, MVI gives
$\eta_j\mapsto 1-\mathbb{E}[(Z_j+c)^+]/(\beta_j+c)\ne\eta_j$. Concretely, shifting all three
farmer-type constraints by $c=2$ moves weighted-$\eta$ by $\approx9\times10^{-2}$
(`check_affine`, "translation"). This is **correct behavior**, not a defect: a translation
changes which scenarios are feasible, and a feasibility measure must respond. $\qquad\blacksquare$

## Scope and consequences

- **Allowed (η-preserving):** independent positive per-constraint scaling (weighted), positive
  variable rescaling (both modes), uniform positive scaling (both modes). These are the maps that
  do not change the *set* of feasible scenarios, only units.
- **Forbidden (η-changing):** translations, sign-flips ($\lambda<0$ reverses the constraint),
  non-uniform scaling of the aggregated form.
- This pins the **symmetry group of η**: the positive scalings $\times$ variable-rescalings. Useful
  downstream as a normalization (one may scale each constraint to $\beta_j=1$ without changing
  weighted-$\eta$) and as a correctness oracle for E3-S12.

## Notes for referee (E2-S10)

- Confirm the paper's intended "affine reparameterizations" are these scalings; if §4 claims a
  broader affine invariance (including translations), that is **false** and must be narrowed — the
  numeric counterexample in (d) settles it.
- The weighted/aggregated asymmetry in (a) vs (c) is worth a sentence in §3: weighted-η enjoys a
  strictly larger invariance group than aggregated-η.
