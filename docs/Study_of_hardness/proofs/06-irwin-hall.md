# 06 — Lemma: generalized Irwin–Hall CDF via inclusion–exclusion (E2-S07)

**Backlog:** E2-S07. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md` (assumptions (A2)–(A4): bounded intervals, uniform priors, independence).
**Mechanized by:** E3-S05 (`formal/Prob/IrwinHall.agda`).
**Code counterpart:** `GeneralizedUniformSum` in `hardness_fechado.py` — `.F`, `.integral_F_0_T`.

This is the analytic engine of the closed form: the exact CDF, and $\int_0^T$ of that CDF, for
a sum of **independent, possibly non-identical** uniform random variables. Every symbol below
is chosen to match the code (`L`, `R`, `K`, `tau`, `sign`).

---

## Setup

Let $U_1,\dots,U_K$ be independent with $U_k\sim U[\ell_k,\ell_k+r_k]$ and width $r_k>0$. Set
$$Y=\sum_{k=1}^K U_k,\qquad
L=\sum_{k=1}^K \ell_k,\qquad
R=\prod_{k=1}^K r_k .$$
For an index subset $J\subseteq\{1,\dots,K\}$ write $\rho_J=\sum_{k\in J}r_k$ and the **breakpoint**
$$\tau_J = L+\rho_J = L+\sum_{k\in J} r_k,$$
with $\tau_\varnothing=L$. Let $[u]_+=\max\{u,0\}$ and $[u]_+^p=([u]_+)^p$ (so $[u]_+^p=0$ for $u\le0$).

> In `build_distribution`, after folding the deterministic offset into the first random term,
> $Y=Z_j$ is exactly this sum with $K=K_j\le n+1$ active terms: $\ell_k$ are the lower endpoints
> $\min(\underline a_{ji}x_i,\overline a_{ji}x_i)$ and $-\overline b_j$, and $r_k$ the widths.

---

## Lemma (Generalized Irwin–Hall)

**(i) CDF.** For all $t\in\mathbb{R}$,
$$\boxed{\;F_Y(t) \;=\; \frac{1}{K!\,R}\sum_{J\subseteq\{1,\dots,K\}} (-1)^{|J|}\,[\,t-\tau_J\,]_+^{\,K}\;}\tag{IH-F}$$

**(ii) Integral of the CDF.** For all $T\in\mathbb{R}$,
$$\boxed{\;\int_0^T F_Y(t)\,dt \;=\; \frac{1}{K!\,R\,(K+1)}\sum_{J\subseteq\{1,\dots,K\}} (-1)^{|J|}\Bigl([\,T-\tau_J\,]_+^{\,K+1}-[\,-\tau_J\,]_+^{\,K+1}\Bigr).}\tag{IH-∫}$$

(IH-F) is `GeneralizedUniformSum.F` (before its numerical clamp to $[0,1]$); (IH-∫) is
`integral_F_0_T`, with the $[-\tau_J]_+^{K+1}$ term realized as `pos_0 = maximum(-tau, 0)`.

---

## Proof of (i)

### Step 1 — reduce to widths from the origin

Let $W_k=U_k-\ell_k\sim U[0,r_k]$ and $W=\sum_k W_k=Y-L$. Then
$F_Y(t)=\Pr(Y\le t)=\Pr(W\le t-L)=F_W(t-L)$, so it suffices to prove
$$f_W(s)=\frac{1}{R}\sum_{J}(-1)^{|J|}\frac{[\,s-\rho_J\,]_+^{\,K-1}}{(K-1)!},
\qquad
F_W(s)=\frac{1}{R}\sum_{J}(-1)^{|J|}\frac{[\,s-\rho_J\,]_+^{\,K}}{K!}, \tag{$\ast$}$$
and then substitute $s=t-L$, using $\rho_J+L=\tau_J$, to recover (IH-F).

### Step 2 — density of $W$ by Laplace transform

Each $W_k$ has density $f_{W_k}(s)=\frac{1}{r_k}\mathbf 1_{[0,r_k]}(s)$, whose one-sided Laplace
transform is
$$\widetilde f_{W_k}(z)=\int_0^{r_k}\frac{1}{r_k}e^{-zs}\,ds=\frac{1-e^{-r_k z}}{r_k z}.$$
By independence (assumption (A4)), the density of $W=\sum_k W_k$ is the convolution
$f_W=f_{W_1}*\cdots*f_{W_K}$, so its transform is the product
$$\widetilde f_W(z)=\prod_{k=1}^K\frac{1-e^{-r_k z}}{r_k z}
=\frac{1}{R\,z^{K}}\prod_{k=1}^K\bigl(1-e^{-r_k z}\bigr).$$
Expand the finite product over subsets (this is the inclusion–exclusion step):
$$\prod_{k=1}^K\bigl(1-e^{-r_k z}\bigr)=\sum_{J\subseteq\{1,\dots,K\}}(-1)^{|J|}e^{-\rho_J z}.$$
Hence
$$\widetilde f_W(z)=\frac{1}{R}\sum_{J}(-1)^{|J|}\frac{e^{-\rho_J z}}{z^{K}}.$$

### Step 3 — invert term by term

Recall the transform pair $\dfrac{s_+^{\,K-1}}{(K-1)!}\;\longleftrightarrow\;\dfrac{1}{z^{K}}$ and
the shift rule (multiplication by $e^{-\rho z}$ $\leftrightarrow$ translation by $\rho$):
$$\frac{e^{-\rho_J z}}{z^{K}}\;\longleftrightarrow\;\frac{[\,s-\rho_J\,]_+^{\,K-1}}{(K-1)!}.$$
Linearity of the inverse transform gives the first identity of $(\ast)$. Since $f_W$ is supported
on $s\ge 0$ and each kernel has a transform for $\operatorname{Re}z>0$ (the kernels are not integrable
without that weight), the finite sum can be inverted term by term there.

### Step 4 — integrate to the CDF

$F_W(s)=\int_{-\infty}^s f_W(u)\,du=\int_0^s f_W(u)\,du$ for $s\ge0$ (and $F_W(s)=0$ for $s<0$,
consistent with all $[\,\cdot\,]_+=0$ there). Using
$\int_0^s [\,u-\rho\,]_+^{\,K-1}\,du=\frac{[\,s-\rho\,]_+^{\,K}}{K}$ (the antiderivative of a
truncated power; valid for every $\rho$, including $\rho=0$),
$$F_W(s)=\frac{1}{R}\sum_{J}(-1)^{|J|}\frac{1}{(K-1)!}\cdot\frac{[\,s-\rho_J\,]_+^{\,K}}{K}
=\frac{1}{R}\sum_{J}(-1)^{|J|}\frac{[\,s-\rho_J\,]_+^{\,K}}{K!},$$
the second identity of $(\ast)$. Substituting $s=t-L$ and $\tau_J=L+\rho_J$ yields (IH-F). $\qquad\blacksquare$

> **Sanity check ($K=1$).** A single $U_1\sim U[\ell_1,\ell_1+r_1]$. (IH-F) gives
> $F_Y(t)=\frac1{r_1}\bigl([t-\ell_1]_+-[t-\ell_1-r_1]_+\bigr)$, the textbook ramp CDF of a
> uniform: $0$ below $\ell_1$, linear with slope $1/r_1$ on $[\ell_1,\ell_1+r_1]$, and $1$ above.
> Matches `GeneralizedUniformSum(l=[ℓ1], r=[r1]).F`.

## Proof of (ii)

Integrate (IH-F) over $[0,T]$, exchanging the finite sum with the integral:
$$\int_0^T F_Y(t)\,dt=\frac{1}{K!\,R}\sum_{J}(-1)^{|J|}\int_0^T [\,t-\tau_J\,]_+^{\,K}\,dt.$$
For any $\tau$, since $\frac{d}{dt}\frac{[\,t-\tau\,]_+^{\,K+1}}{K+1}=[\,t-\tau\,]_+^{\,K}$,
$$\int_0^T [\,t-\tau\,]_+^{\,K}\,dt=\frac{[\,T-\tau\,]_+^{\,K+1}-[\,0-\tau\,]_+^{\,K+1}}{K+1}
=\frac{[\,T-\tau\,]_+^{\,K+1}-[\,-\tau\,]_+^{\,K+1}}{K+1}.$$
Substituting back gives (IH-∫). $\qquad\blacksquare$

> **Why the $[-\tau_J]_+^{K+1}$ lower-limit term matters.** If $L\ge 0$ then every
> $\tau_J\ge 0$, so $[-\tau_J]_+=0$ and the term vanishes. But in the hardness application
> $L$ contains $-\overline b_j$ and is frequently **negative**, so some $\tau_J<0$ and the term
> is genuinely nonzero. Dropping it leaks the mass of $Z_j$ in the region $t<0$ (constraint
> satisfied) into the integral — the precise bug the `pos_0` correction and the
> `positive_part_terms` non-negative-shift expansion were introduced to fix (see the docstring
> in `hardness_fechado.py`). This is also why the *aggregated* CDF (E2-S08) must expand $Z_j^+$,
> not $Z_j$.

---

## Properties carried downstream

From (IH-F), under (A2)–(A4):

- **$F_Y$ is a CDF:** non-decreasing (each $[t-\tau_J]_+^K$ is non-decreasing and the
  alternating sum telescopes to a true convolution of densities $\ge 0$), $F_Y(t)=0$ for
  $t\le L$, $F_Y(t)=1$ for $t\ge L+\sum_k r_k=\tau_{\{1,\dots,K\}}$ (the support's right end).
  These are the only facts boundedness (`01-boundedness.md`) consumes — it needs just
  $0\le F_Y\le 1$.
- **Piecewise polynomial of degree $K$**, with knots at the breakpoints $\{\tau_J\}$.

### Attribution (referee Minor 10)

Irwin (1927) and Hall (1927) treat only the **identically-distributed** case ($\ell_k\equiv 0$,
$r_k\equiv 1$), for which (IH-F) reduces to the classical Irwin–Hall CDF. The
**heterogeneous-range** formula (IH-F) itself is *not* theirs: the CDF of a sum of independent
uniforms with unequal ranges goes back at least to **Olds (1952)**, with modern treatments and
alternative derivations by **Bradley & Gupta (2002)** and **Sadooghi-Alvandi, Nematollahi &
Habibi (2009)**. The paper must cite these as the sources of eq. `\eqref{cdf_irwinhall}` and
reserve the Irwin/Hall citations for the iid special case; the Laplace-transform proof above is
included for self-containment and to lock the code's conventions (`L`, `R`, `tau`, `sign`), not
as a novelty claim.

- Irwin, J. O. (1927). On the frequency distribution of the means of samples from a population
  having any law of frequency with finite moments. *Biometrika* 19(3/4):225–239.
- Hall, P. (1927). The distribution of means for samples of size $N$ drawn from a population in
  which the variate takes values between 0 and 1, all such values being equally probable.
  *Biometrika* 19(3/4):240–245.
- Olds, E. G. (1952). A note on the convolution of uniform distributions.
  *Annals of Mathematical Statistics* 23(2):282–285.
- Bradley, D. M., Gupta, R. C. (2002). On the distribution of the sum of $n$ non-identically
  distributed uniform random variables. *Annals of the Institute of Statistical Mathematics*
  54(3):689–700.
- Sadooghi-Alvandi, S. M., Nematollahi, A. R., Habibi, R. (2009). On the distribution of the
  sum of independent uniform random variables. *Statistical Papers* 50:171–175.

## Notes for referee (E2-S10)

- The Laplace-transform proof is the cleanest to state but the **E3-S05 mechanization is
  constructive by induction on $K$** (convolve $f_W$ with one more $U[0,r_{K+1}]$ and re-index
  subsets). Both should be cross-checked numerically against the recursive convolution on small
  $K$, as E3-S05's audit artifact requires. The induction is the formalizable route; this note
  is the human source of truth.
- The normalization right-endpoint value $F_Y(\tau_{\{1..K\}})=1$ should be verified as an
  identity $\sum_J(-1)^{|J|}(\,\sum_{k\notin J}r_k)^K = K!\,R$ — worth stating as a corollary so
  E3 can reuse it for the $\eta\to1$ limit (E2-S03).
