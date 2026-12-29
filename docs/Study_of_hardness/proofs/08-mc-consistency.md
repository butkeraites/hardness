# 08 — Theorem: Monte-Carlo estimator consistency (E2-S09)

**Backlog:** E2-S09. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`, `02-recovery.md` (MVI), `07-aggregated.md` (aggregate MVI).
**Mechanized by:** — (analysis result; corroborated numerically, not in the Agda cone).
**Code counterpart:** `compute_hardness_from_violations` / `bootstrap_hardness` in `hardness_com_sampling.py`.

The sampling engine estimates the **aggregated** hardness without the closed form. This note proves
it is strongly consistent, identifies the regular $\sqrt N$ part that the bootstrap CIs rely on, and
flags the one non-standard piece (the sample-max brittleness).

---

## The estimator

Given $N$ i.i.d. scenarios $\vec v^{(1)},\dots,\vec v^{(N)}\sim\mathrm{Unif}(\mathcal V)$ (A3–A4),
form the per-scenario aggregate violation
$$S_k=\sum_{j=1}^m\bigl(Z_j(\vec x,\vec v^{(k)})\bigr)^+\ \ (\ge0),\qquad k=1,\dots,N.$$
The code computes (lines 35–64 of `hardness_com_sampling.py`):
$$\widehat\beta_N=\sum_{j=1}^m\max_{1\le k\le N}\bigl(Z_{jk}\bigr)^+,\qquad
\widehat\Pi_N(\alpha)=\frac1N\sum_{k=1}^N\mathbf 1\{\alpha\widehat\beta_N\ge S_k\}=\widehat F_N(\alpha\widehat\beta_N),\qquad
\widehat\eta_N=\int_0^1\widehat\Pi_N(\alpha)\,d\alpha,$$
where $\widehat F_N$ is the empirical CDF of $\{S_k\}$. The target is the aggregated hardness
$\eta=\int_0^1 F_S(\alpha B)\,d\alpha=\frac1B\int_0^B F_S$ with $B=\sum_j\beta_j$ (`07-aggregated.md`).

> The integrals over $\alpha$ are computed by `np.trapezoid` on a 1001-point grid. The integrand is a
> step function, so the grid error is $O(1/M)$ for $M$ panels, and in general it does not vanish as
> $N\to\infty$ ($Z\equiv1$ returns $1/(2M)$ instead of $0$). It can vanish in the limit: for
> $Z\sim U[0,1]$, $F_S$ is affine on $[0,B]$ and the trapezoid rule is exact. The theorem below is about the exact
> $\alpha$-integral $1-\overline S_N/\widehat\beta_N$, not about the fixed grid.

## Theorem (strong consistency)

Under (A2)–(A4), if $B>0$ and every row with $\beta_j>0$ has at least one term of positive width
($K_j\ge1$), then $\widehat\eta_N\to\eta$ almost surely as $N\to\infty$. (The width condition is what
makes $F_S$ Lipschitz on $[0,B]$ in step (II); for $Z\equiv1$, $F_S$ is a step at $B=1$.)

### Proof

Two sampling errors, separated by the triangle inequality:
$$|\widehat\eta_N-\eta|
\le\underbrace{\int_0^1\bigl|\widehat F_N(\alpha\widehat\beta_N)-F_S(\alpha\widehat\beta_N)\bigr|d\alpha}_{(\mathrm I)}
+\underbrace{\int_0^1\bigl|F_S(\alpha\widehat\beta_N)-F_S(\alpha B)\bigr|d\alpha}_{(\mathrm{II})}.$$

- **(I) — empirical CDF.** The $S_k$ are i.i.d. with CDF $F_S$, so by the **Glivenko–Cantelli
  theorem** $\sup_t|\widehat F_N(t)-F_S(t)|\to0$ a.s.; hence $(\mathrm I)\le\sup_t|\widehat F_N-F_S|\to0$ a.s.
- **(II) — brittleness.** Each $\max_k(Z_{jk})^+$ is the running maximum of i.i.d. bounded variables
  whose essential supremum is $\beta_j$ (the continuous $Z_j^+$ attains values arbitrarily close to
  $\beta_j$ on the box, A2); a running maximum converges a.s. up to the essential supremum, so
  $\max_k(Z_{jk})^+\uparrow\beta_j$ and $\widehat\beta_N\to B$ a.s. $F_S$ is Lipschitz on $[0,B]$
  (bounded density, `07-aggregated.md`) with constant $\Lambda$, so
  $(\mathrm{II})\le\int_0^1\Lambda\,\alpha\,|\widehat\beta_N-B|\,d\alpha=\tfrac{\Lambda}{2}|\widehat\beta_N-B|\to0$ a.s.

Both terms vanish a.s., so $\widehat\eta_N\to\eta$ a.s. $\qquad\blacksquare$

## The regular $\sqrt N$ part (why the bootstrap is valid)

Freeze the brittleness at its true value $B$ and define the *oracle* estimator
$\widehat\eta_N^{\,\circ}=\int_0^1\widehat F_N(\alpha B)\,d\alpha$. Exchanging the finite sum and the
$\alpha$-integral, and using $\int_0^1\mathbf 1\{\alpha B\ge S_k\}\,d\alpha=1-S_k/B$ (as $0\le S_k\le B$),
$$\widehat\eta_N^{\,\circ}=\frac1N\sum_{k=1}^N\Bigl(1-\frac{S_k}{B}\Bigr)=1-\frac{\overline S_N}{B}.$$
So the oracle estimator is a **plain sample mean**, estimating the aggregate MVI
$\eta=1-\mathbb{E}[S]/B$ (`07-aggregated.md`). By the CLT,
$$\sqrt N\bigl(\widehat\eta_N^{\,\circ}-\eta\bigr)\ \xrightarrow{d}\ \mathcal N\!\Bigl(0,\ \tfrac{\operatorname{Var}(S)}{B^2}\Bigr),$$
and the nonparametric bootstrap over scenarios (resampling $\{S_k\}$, `bootstrap_hardness`) is the
empirical plug-in for this sampling distribution — consistent for the mean functional, so the
percentile interval $[\,q_{\alpha/2},q_{1-\alpha/2}\,]$ is asymptotically valid at level $1-\alpha$.

## The non-standard part (honest caveat)

The deployed estimator uses $\widehat\beta_N$, not $B$. The sample maximum is an **extreme-value
statistic**: it converges from below at rate $N^{-1/K_j}$ (polynomial, not $\sqrt N$), with a
non-Gaussian (Weibull-type) limit. Consequences, to state in §6/§7:

1. **Downward bias, where $B>0$ and $K_j\ge1$.** $\widehat\beta_N\le B$ always, so
   $\widehat\eta_N\le\widehat\eta_N^{\,\circ}$. The bias is of order $N^{-1/K}$, with $K$ the largest $K_j$
   among the rows with $\beta_j>0$. Against the $N^{-1/2}$ sampling noise it is negligible for $K=1$,
   of the same order for $K=2$, and dominant for $K\ge3$. For one row $Z\sim U[0,1]$ it is exact:
   given the maximum $M$ of the sample, $\mathbb E[\overline S_N/M]=\tfrac12+\tfrac1{2N}$, so the bias is
   $-1/(2N)$. If $B=0$ (e.g. $Z=U+V+W-4$) the estimate is exactly $1$ and there is no bias.
2. **Regime.** The $\sqrt N$ calibration above needs $|\widehat\beta_N-B|=o(N^{-1/2})$. That holds when
   every row with $\beta_j>0$ has $K_j=1$; it fails for $K_j\ge2$ however large $N$ is, so no coverage
   is claimed there for the bootstrap that re-maxes each resample. No finite-sample coverage is
   claimed in any case: for $N=1$ and $Z\sim U[0,1]$ the percentile interval is $\{0\}$ ($\{1/2000\}$ on
   the 1001-point grid), and it never covers $\eta=\tfrac12$.
3. **Mitigations** (for the experiment design, E5/E6): report $\widehat\beta_N$ with its own
   convergence diagnostic, or — since the brittleness has the *closed form* $\beta_j=\sum_i\overline a_{ji}x_i-\underline b_j$
   — plug in the **exact** $B$ and bootstrap only the empirical CDF, removing the extreme-value
   error entirely. This hybrid is recommended: what is left is the sample mean of the previous section.

## Numerical corroboration

`check_proofs.py::check_mc_consistency`:
- $\widehat\eta_N\to$ closed-form aggregated $\eta$ as $N$ grows ($|\widehat\eta_N-\eta|$ shrinks
  like $N^{-1/2}$ on the regular part);
- the aggregate identity $\eta=1-\mathbb{E}[S]/B$ matches `hardness_aggregated` to MC error;
- the exact-$B$ oracle $1-\overline S_N/B$ has empirical $\sqrt N$ error consistent with
  $\operatorname{sd}(S)/B$.

## Notes for referee (E2-S10)

- This is the one E2 result with **no Agda counterpart** (it is about the *estimator*, not the
  measure); it lives in the paper and the numeric harness, not the `formal/` cone. Confirm that's
  acceptable for the "every theorem mechanized" framing — it is a probabilistic limit theorem, out
  of scope for the §4 property formalization.
- The two engines sharing no code (closed form vs. sampling) makes their agreement (H4, E6-S04) a
  strong correctness check; consistency here is its theoretical backing.
- Decide whether to switch the service's sampling engine to the **exact-$B$ hybrid** (caveat 3); if
  so, `compute_hardness_from_violations` should accept an optional known $\beta$ vector.
