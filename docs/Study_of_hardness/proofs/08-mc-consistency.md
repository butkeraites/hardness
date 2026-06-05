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

> The integrals over $\alpha$ are computed by `np.trapezoid` on a 1001-point grid; the grid error is
> $O(\text{grid}^{-2})$ and is not a statistical error — we analyze the exact $\alpha$-integral.

## Theorem (strong consistency)

Under (A2)–(A4), $\widehat\eta_N\to\eta$ almost surely as $N\to\infty$.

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

1. **Downward bias.** $\widehat\beta_N\le B$ always, so $\widehat\eta_N$ inherits a small bias that
   decays slower than the $\sqrt N$ statistical noise; for small $N$ the estimate is mildly biased
   and the bootstrap (which re-maxes each resample) is **slightly anti-conservative**.
2. **Regime.** The CLT/bootstrap calibration is trustworthy once $N$ is large enough that
   $|\widehat\beta_N-B|=o(N^{-1/2})$ relative to $\operatorname{sd}(S)/(B\sqrt N)$; the code already
   surfaces $\widehat\beta_N$ separately so this can be monitored.
3. **Mitigations** (for the experiment design, E5/E6): report $\widehat\beta_N$ with its own
   convergence diagnostic, or — since the brittleness has the *closed form* $\beta_j=\sum_i\overline a_{ji}x_i-\underline b_j$
   — plug in the **exact** $B$ and bootstrap only the empirical CDF, removing the extreme-value
   error entirely. This hybrid is recommended and makes the bootstrap fully regular.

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
