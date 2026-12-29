# 07 — Theorem: aggregated CDF of $S=\sum_j Z_j^+$ (E2-S08)

**Backlog:** E2-S08. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`, `06-irwin-hall.md` (the $Z_j$ density), `02-recovery.md` (MVI).
**Mechanized by:** E3-S07 (`formal/Model/Aggregated.agda`).
**Code counterpart:** `positive_part_terms` + `OPUUHardness.hardness_aggregated_fs` in
`hardness_fechado.py` (the explicit-$F_S$ path; the *production* aggregated engine is the
linear `hardness_aggregated` — see the $O(m)$ corollary below).

This is the exact CDF of the aggregate violation $S=\sum_{j=1}^m Z_j^+$ and the closed form of
$\int_0^B F_S$ that defines aggregated hardness. The derivation is a **nested inclusion–exclusion**:
inclusion–exclusion *within* each constraint (the Irwin–Hall breakpoints, `06-irwin-hall.md`) and a
second expansion *across* constraints (which subset is strictly positive). Every step matches a line
of `hardness_aggregated_fs`.

---

## Setup: each $Z_j^+$ is an atom plus a one-sided density

Fix $\vec x\ge0$ and let the active constraints be $\mathcal A=\{j:\beta_j>0\}$ (for $j\notin\mathcal A$,
$\widehat\beta_j\le0$ so $Z_j\le0$ a.s. and $Z_j^+\equiv0$ — a pure atom at $0$, $\pi_j=1$). For
$j\in\mathcal A$ the positive part has the **mixed law**
$$\mathcal L(Z_j^+)=\pi_j\,\delta_0+h_j(y)\,dy\ \text{on }(0,\infty),\qquad
\pi_j=F_{Z_j}(0)=\Pr(Z_j\le0),\quad h_j(y)=f_{Z_j}(y)\ (y>0),$$
where (from the Irwin–Hall density, the derivative of (IH-F))
$$f_{Z_j}(y)=\frac{1}{(K_j-1)!\,R_j}\sum_{J\subseteq\{1..K_j\}}(-1)^{|J|}[\,y-\tau_J\,]_+^{K_j-1}.$$

### Lemma 1 (non-negative-shift expansion of $h_j$ — `positive_part_terms`)

On $y>0$, $h_j$ admits a representation with **only non-negative shifts**:
$$h_j(y)=\sum_{(b,a,p)\in\mathcal T_j} b\,[\,y-a\,]_+^{\,p},\qquad a\ge0,$$
where $\mathcal T_j$ is a family indexed by the $J$ with $\tau_J>0$ and by $d$ (repeated triples are kept; $[u]_+^0=\mathbf 1\{u>0\}$),
with $c_j=\tfrac{1}{(K_j-1)!R_j}$:
- each $\tau_J>0$ contributes one term $(b,a,p)=\bigl((-1)^{|J|}c_j,\ \tau_J,\ K_j-1\bigr)$;
- each $\tau_J\le0$ is *always active* for $y>0$, so $[\,y-\tau_J\,]^{K_j-1}$ is an ordinary
  polynomial; binomial-expanding it about $0$,
  $[\,y-\tau_J\,]^{K_j-1}=\sum_{d=0}^{K_j-1}\binom{K_j-1}{d}(-\tau_J)^{K_j-1-d}\,[\,y-0\,]_+^{\,d}$,
  contributes $(-1)^{|J|}c_j\binom{K_j-1}{d}(-\tau_J)^{K_j-1-d}$ to the coefficient of $y^d$. These
  contributions are **collected by degree**: one term $(b,0,d)$ for each $d\in\{0,\dots,K_j-1\}$, whose
  $b$ is their sum over all $J$ with $\tau_J\le0$ (as in the paper and in `positive_part_terms`).

So $|\mathcal T_j|\le 2^{K_j}+K_j-1$: there are monomials only if some $\tau_J\le0$. The bound is false
before collecting: $L=-\tfrac32$, widths $1,2$ give $6>5$ separate terms, and $4$ after collecting.

*Proof.* Split the Irwin–Hall sum by the sign of $\tau_J$. For $\tau_J>0$ the truncated power
$[y-\tau_J]_+^{K_j-1}$ already has a non-negative shift. For $\tau_J\le0$ and $y>0$ we have
$y-\tau_J>0$, so the truncation is inactive and $[y-\tau_J]_+^{K_j-1}=(y-\tau_J)^{K_j-1}$, a genuine
polynomial; the binomial theorem rewrites it in the monomial basis $[y-0]_+^d=y^d$. $\qquad\square$

> **Why non-negative shifts are mandatory.** A negative shift $[\,y-\tau_J\,]_+$ with $\tau_J<0$
> would carry the mass of $Z_j$ on $y<0$ (the *satisfied* region) into the convolution, producing
> $F_S>1$ and $\eta>1$. Lemma 1 strips that mass into the atom $\pi_j$ instead — the bug fix
> recorded in the `positive_part_terms` docstring. The atoms $\pi_j=F_{Z_j}(0)$ hold exactly the
> $y\le0$ probability.

## The convolution kernel

### Lemma 2 (truncated-power convolution)

For $a,a'\ge0$ and integers $p,p'\ge0$,
$$\bigl([\,\cdot-a\,]_+^{\,p}\bigr)*\bigl([\,\cdot-a'\,]_+^{\,p'}\bigr)(y)
=\frac{p!\,p'!}{(p+p'+1)!}\,[\,y-a-a'\,]_+^{\,p+p'+1},$$
and inductively, for $n$ factors,
$$\Bigl(\!*_{i=1}^n[\,\cdot-a_i\,]_+^{\,p_i}\Bigr)(y)
=\frac{\prod_i p_i!}{\bigl(\sum_i p_i+n-1\bigr)!}\,\Bigl[\,y-\textstyle\sum_i a_i\,\Bigr]_+^{\,\sum_i p_i+n-1}.$$

*Proof.* Translation-equivariance of convolution reduces to $a=a'=0$:
$\int_0^y u^p(y-u)^{p'}du=y^{p+p'+1}B(p+1,p'+1)=y^{p+p'+1}\frac{p!\,p'!}{(p+p'+1)!}$ (Euler Beta
integral). Induct for $n$ factors. $\qquad\square$

## Theorem (aggregated CDF and its integral)

Let $S=\sum_{j=1}^m Z_j^+$, $B=\sum_{j=1}^m\beta_j$. Conditioning on the subset $\mathcal B\subseteq\mathcal A$
of constraints that are **strictly positive** (the others contribute their atom), independence (A4)
gives, for $t\ge0$,
$$F_S(t)=\sum_{\mathcal B\subseteq\mathcal A}\Bigl(\prod_{j\notin\mathcal B}\pi_j\Bigr)\,
\int_0^t\Bigl(\!*_{j\in\mathcal B} h_j\Bigr)(y)\,dy. \tag{FS}$$
Substituting Lemma 1 (expand each $h_j$ over $\mathcal T_j$) and Lemma 2 (convolve), the
$\mathcal B$-term with a choice $(b_j,a_j,p_j)_{j\in\mathcal B}\in\prod_{j\in\mathcal B}\mathcal T_j$
and $n=|\mathcal B|$ contributes to $F_S$ a single truncated power
$$\Bigl(\prod_{j\notin\mathcal B}\pi_j\Bigr)\frac{\prod_{j\in\mathcal B}b_j\,p_j!}{e!}\,[\,t-A\,]_+^{\,e},
\qquad A=\sum_{j\in\mathcal B}a_j,\quad e=\sum_{j\in\mathcal B}p_j+n, \tag{FS-term}$$
(the empty $\mathcal B=\varnothing$ gives the constant atom term $\prod_j\pi_j$, i.e. $S=0$ w.p.
$\prod_j\pi_j$). Integrating $\int_0^B[\,t-A\,]_+^{e}\,dt=[\,B-A\,]_+^{e+1}/(e+1)$,

$$\boxed{\;\int_0^B F_S(t)\,dt=B\prod_{j=1}^m\pi_j
+\!\!\sum_{\varnothing\ne\mathcal B\subseteq\mathcal A}\ \sum_{(b_j,a_j,p_j)\in\prod_{j\in\mathcal B}\mathcal T_j}
\Bigl(\prod_{j\notin\mathcal B}\pi_j\Bigr)\frac{\prod_{j\in\mathcal B}b_j p_j!}{(e+1)!}\,[\,B-A\,]_+^{\,e+1}\;}\tag{∫FS}$$

and aggregated hardness is $\eta(\vec x)=\dfrac1B\displaystyle\int_0^B F_S(t)\,dt$.

**Term-for-term, (∫FS) is `hardness_aggregated_fs`:** `integral_FS = prod(pis)*B` is the first term;
the triple loop over `combinations(active,n)` × `product(terms_by_j)` builds the rest, with
`coef = prefactor * prod(b*factorial(p))`, `expo = Psum + n = e`, and the increment
`coef * val**(expo+1)/factorial(expo+1)` equal to (FS-term) integrated, `val = [B-A]_+`. $\qquad\blacksquare$

## Corollaries / cross-checks

- **Normalization $F_S(B)=1$.** $B=\sum_j\beta_j$ is the right endpoint of $S$'s support (each
  $Z_j^+\le\beta_j$), so $S\le B$ a.s. and $F_S(B)=1$. Together with boundedness this re-confirms
  $\eta=\frac1B\int_0^B F_S\in[0,1]$.
- **Aggregate mean-violation identity.** Since $S\ge0$ with $\sup S=B$, the MVI of `02-recovery.md`
  applied to $S$ gives
  $$\eta(\vec x)=1-\frac{\mathbb{E}[S]}{B}=1-\frac{\sum_{j}\mathbb{E}[Z_j^+]}{\sum_j\beta_j}.$$
  This is the closed-form/sampling bridge used in `08-mc-consistency.md` and a cheap numeric oracle.
- **Validation.** `check_proofs.py::check_aggregated` compares (∫FS)/B (i.e. `hardness_aggregated_fs`)
  against a direct Monte-Carlo estimate of $1-\mathbb{E}[S]/B$ on $m\ge2$ instances; they agree to
  MC error.

### Corollary ($O(m)$ computability of aggregated hardness)

> Given the per-constraint pairs $(\mathbb{E}[Z_j^+],\beta_j)_{j=1}^m$, aggregated hardness
> $$\eta_{\mathrm{agg}}(\vec x)\;=\;1-\frac{\sum_{j}\mathbb{E}[Z_j^+]}{\sum_j\beta_j}$$
> costs $O(m)$ arithmetic operations. Each input pair is computed per constraint:
> $\mathbb{E}[Z_j^+]=\beta_j-\int_0^{\beta_j}F_{Z_j}(t)\,dt$ (per-constraint MVI,
> `02-recovery.md`) costs $O(2^{K_j})$ via (IH-∫) of `06-irwin-hall.md`. For bounded
> $K_j\le\bar K$ the total cost is $O(m\,2^{\bar K})$, and for $K_j=1$ (a single uncertain
> term per constraint — e.g. the CVRP regimes) each $\mathbb{E}[Z_j^+]$ is an elementary
> one-line integral.

**No cross-constraint independence is consumed.** The identity uses only **linearity of
expectation**: $\mathbb{E}[S]=\sum_j\mathbb{E}[Z_j^+]$ holds for *arbitrarily dependent*
$Z_1,\dots,Z_m$. Assumption (A4) *across constraints* is consumed **only** by the explicit-$F_S$
theorem (FS) above — never by this corollary. (Within-constraint independence is still used to
obtain each marginal $F_{Z_j}$ from `06-irwin-hall.md`.)

**Code counterpart.** This corollary *is* `hardness_fechado.OPUUHardness.hardness_aggregated`
(the linear production path: per-constraint `E_Zplus` summed against `betas`); the explicit-$F_S$
path survives as `hardness_aggregated_fs`, kept as a cross-validation of Theorem (FS) — the two
agree bit-for-bit on the farmer instance. The complexity consequences (and what they retract in
the submitted manuscript) are formalized as C-3/C-4 in `09-complexity.md`.

## Notes for referee (E2-S10)

- Cost of the **explicit-$F_S$ path** is
  $O\bigl(\sum_{j\in\mathcal A}K_j2^{K_j}+\prod_{j\in\mathcal A}(1+|\mathcal T_j|)\bigr)$ (building the
  $\mathcal T_j$, then the terms) with $|\mathcal T_j|\le 2^{K_j}+K_j-1$ after collecting — exponential in $\sum_jK_j$. §5 must state this
  honestly (it feeds H5, E6-S05) — **but scoped to $F_S$ only**: by the $O(m)$ corollary above,
  $\eta_{\mathrm{agg}}$ itself never pays this cost (see `09-complexity.md` C-3/C-4 for the split
  and for the manuscript claims this retracts).
- **Catastrophic cancellation.** (∫FS) is an alternating sum of large truncated powers; for large
  $K_j$ or $m$ it loses precision. Flag for §5 and for E3-S07 (the Agda version over exact rationals
  is immune, a point in favor of the formalization).
- The matching theorem in `main.tex` (referenced as `\ref{thm:FS}`, eq. `\eqref{eq:hpos}`) should be
  reconciled symbol-for-symbol with (∫FS) during the notation-lock (E3-S08).
