# 09 — Complexity of evaluating hardness (revision P1, referee Major 4)

**Backlog:** major-revision workstream P1 (referee Major 4; to be reconciled into `BACKLOG.md`
as an E2 follow-on story). **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`, `02-recovery.md` (MVI), `06-irwin-hall.md` (IH-F / IH-∫),
`07-aggregated.md` (Theorem (FS) and the $O(m)$ corollary).
**Paper counterpart:** Section 4 complexity statements.
**Mechanized by:** none — cited/structural (cost counts and literature reductions, not
analytic theorems over `RealsWithIntegral`).

The referee (Major 4) observed that the submitted manuscript conflated three distinct
computational problems and justified an experimental methodology by a non-existent obstruction.
This note separates them and attaches an explicit complexity statement to each, so that §4 can
state "computation and complexity" honestly. Each statement is tagged **PROVEN** (argument
given here) or **CITED** (literature result, with the precise statement and source).

The three problems, for a fixed $\vec x\ge 0$ on the interval-LP family of `00-model.md`:

| Problem | Needs | Cost (this note) |
|---|---|---|
| (P-w) weighted $\eta=\sum_j p_j\eta_j$ | per-constraint $\mathbb{E}[Z_j^+]$, $\beta_j$ | $O(\sum_j 2^{K_j})$ exact (C-1); #P-hard in $K_j$ (C-2) |
| (P-a) aggregated $\eta_{\mathrm{agg}}$ | the *same* per-constraint pairs, summed | $O(m)$ given the pairs (C-3) |
| (P-S) full CDF $F_S$ | nested inclusion–exclusion over constraints | exponential in $|\mathcal A|$ (C-4); needed only for distributional functionals of $S$ |

---

## C-1 (PROVEN) — exact per-constraint evaluation costs $\Theta(2^{K_j})$

> Evaluating $F_{Z_j}(t)$, $\int_0^T F_{Z_j}$, $\mathbb{E}[Z_j^+]$, or $\eta_j(\vec x)$ via the
> generalized Irwin–Hall closed form of `06-irwin-hall.md` costs $\Theta(2^{K_j})$ arithmetic
> operations, where $K_j$ is the number of active (positive-width) random terms of constraint
> $j$. Consequently the weighted hardness $\eta(\vec x)=\sum_j p_j\eta_j(\vec x)$ costs
> $O\bigl(\sum_{j=1}^m 2^{K_j}\bigr)\le O\bigl(m\,2^{\bar K}\bigr)$, $\bar K=\max_j K_j$.

*Argument.* (IH-F) and (IH-∫) are alternating sums with exactly $2^{K_j}$ terms, one per subset
$J\subseteq\{1,\dots,K_j\}$. Each term costs $O(1)$ given its breakpoint $\tau_J$, and the
$\tau_J$ are produced in $O(2^{K_j})$ total by extending subsets one element at a time
($\tau_{J\cup\{k\}}=\tau_J+r_k$).

> **Implementation note.** `GeneralizedUniformSum` does not loop over the $2^{K_j}$ terms one
> by one: it sums them exactly (integer arithmetic on the dyadic inputs, hence no catastrophic
> cancellation) by expanding two halves of the components and combining them through prefix
> moments, at $O(2^{K_j/2}K_j)$ big-integer operations per point. The bound above is the cost of
> the formula as written; #P-hardness (C-2) still rules out a polynomial method.
The term count is also a lower bound *for this formula*: all $2^{K_j}$ summands are present, so
the inclusion–exclusion route is $\Theta(2^{K_j})$, not merely $O$. From one (IH-∫) evaluation,
$\mathbb{E}[Z_j^+]=\beta_j-\int_0^{\beta_j}F_{Z_j}$ (per-constraint MVI, `02-recovery.md`) and
$\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$ follow in $O(1)$ (plus $O(n)$ for $\beta_j$ itself, eq. (β̂)
of `00-model.md`). $\qquad\blacksquare$

This is the cost of *the algorithm the paper uses* (and the justification for the closed-form
engine's variable cap, `HARDNESS_CLOSED_FORM_MAX_VARS`). That no fundamentally better exact
route should be expected is C-2.

## C-2 (CITED) — per-constraint exact evaluation is #P-hard in $K_j$

**(a) CDF evaluation.** After the rescaling of `06-irwin-hall.md` Step 1 (each uniform to
$[0,1]$), evaluating the CDF at a point is exactly a *hypercube–halfspace slice volume*:
$$F_{Z_j}(t)\;=\;\operatorname{Vol}\Bigl(\bigl\{v\in[0,1]^{K_j}\,:\,\textstyle\sum_k r_k v_k\le t-L\bigr\}\Bigr),$$
the volume of a knapsack polytope. Computing this volume is **#P-hard** (with $K_j$ part of the
input):

> Dyer, M. E., Frieze, A. M. (1988). On the complexity of computing the volume of a
> polyhedron. *SIAM Journal on Computing* 17(5):967–974.

So the $\Theta(2^{K_j})$ term count of C-1 reflects a genuine obstruction, not an artifact of
the inclusion–exclusion derivation.

**(b) Truncated-mean evaluation.** The expectation itself — hence $\eta_j$ via the MVI — is
also #P-hard to evaluate. **Verified statement** (we checked the source; the pre-approved
fallback of scoping the #P claim to $F$-evaluation only was *not* needed):

> Hanasusanto, G. A., Kuhn, D., Wiesemann, W. (2016). A comment on "computational complexity
> of stochastic programming problems". *Mathematical Programming* 159(1–2):557–569.
> **Corollary 1:** *"For fixed values $\alpha\in\mathbb{R}_+^k$ and $\beta\in\mathbb{R}_+$,
> approximating the expectation $\mathbb{E}\bigl[\max\{\alpha^\top\tilde\xi-\beta,\,0\}\bigr]$
> to within an absolute accuracy $\delta$ that satisfies the condition of Theorem 1 is #P-hard
> even if $\tilde\xi$ follows the uniform distribution supported on $[0,1]^k$."*

This is precisely our truncated mean. *Embedding into the interval-LP family:* take one
constraint with $n=k$ variables, $\vec x=\mathbf e\ge 0$, coefficient intervals
$a_{ji}\in[0,\alpha_i]$, and the point interval $b_j\in[\beta,\beta]$; then
$Z_j=\sum_i\alpha_i u_i-\beta$ with $u_i$ iid $U[0,1]$, so
$\mathbb{E}[Z_j^+]=\mathbb{E}[\max\{\alpha^\top\tilde\xi-\beta,0\}]$. Hence approximating
$\mathbb{E}[Z_j^+]$ to sufficiently high accuracy — *a fortiori* computing it exactly — is
#P-hard in $K_j$, and the same holds for $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$ ($\beta_j$ is
computable in $O(n)$, eq. (β̂)). Their reduction chain: #Parity $\to$ knapsack-polytope volume
to accuracy $\epsilon$ (their Lemma 1, repairing Dyer–Stougie and building on Dyer–Frieze)
$\to$ the derivative link $\operatorname{Vol}(P(\alpha,\beta))=\mathcal Q'(\alpha,\beta)+1$
(their Lemma 2) $\to$ expectation evaluation (their Theorem 1, then Corollary 1).

**What C-2 licenses the paper to say.** The hardness is *in the per-constraint dimension
$K_j$*: it justifies (i) the exponential closed form C-1 as reasonable, (ii) the variable cap
on the exact engine, and (iii) sampling as the fallback **when $K_j$ is large**. It does *not*
justify any claim of hardness in the number of constraints $m$ — see C-3.

## C-3 (PROVEN) — aggregated hardness is $O(m)$ given the truncated means

> Given the per-constraint pairs $(\mathbb{E}[Z_j^+],\beta_j)_{j=1}^m$,
> $$\eta_{\mathrm{agg}}(\vec x)=1-\frac{\sum_j\mathbb{E}[Z_j^+]}{\sum_j\beta_j}$$
> costs $O(m)$ arithmetic operations.

*Argument (one line).* The aggregate MVI (`07-aggregated.md`, corollary) plus **linearity of
expectation**, $\mathbb{E}[S]=\sum_j\mathbb{E}[Z_j^+]$ — which holds for *arbitrarily dependent*
$Z_j$, so **no cross-constraint independence** (no part of (A4) across rows), no convolution,
and no subset enumeration is involved. $\qquad\blacksquare$

Combined with C-1: exact $\eta_{\mathrm{agg}}$ costs $O(\sum_j 2^{K_j})$ after the $O(mn)$ reading of the data; for bounded
$K_j$, $O(m\,2^{\bar K})$; and for $K_j=1$ (one uncertain term per constraint — the CVRP
regimes, $m\approx 100$) each $\mathbb{E}[Z_j^+]$ is an elementary one-line integral and the
whole evaluation is $O(m)$. Code counterpart:
`hardness_fechado.OPUUHardness.hardness_aggregated` (the linear production path; the
explicit-$F_S$ path survives as `hardness_aggregated_fs` for cross-validation, see C-4).

## C-4 (PROVEN) — the explicit $F_S$ is exponential and is needed only for distributional functionals

> The explicit aggregated CDF of Theorem (FS) (`07-aggregated.md`; the paper's Remark `rem:FS`) costs
> $$O\Bigl(\sum_{j\in\mathcal A}K_j2^{K_j}+\prod_{j\in\mathcal A}\bigl(1+|\mathcal T_j|\bigr)\Bigr),\qquad
> |\mathcal T_j|\le 2^{K_j}+K_j-1\ \text{(monomials collected by degree)},$$
> arithmetic operations, where $\mathcal A=\{j:\beta_j>0\}$ is the set of active constraints. It
> is required only for **distributional functionals of $S$** beyond its mean — quantiles, tail
> probabilities $\Pr(S\le t)$, CVaR-type quantities — and **not** for $\eta_{\mathrm{agg}}$,
> which consumes only $\mathbb{E}[S]$ (C-3).

*Argument.* The term count of (∫FS) is exact: summing over $\mathcal B\subseteq\mathcal A$ and
over $\prod_{j\in\mathcal B}\mathcal T_j$ gives
$$\sum_{\mathcal B\subseteq\mathcal A}\ \prod_{j\in\mathcal B}|\mathcal T_j|
\;=\;\prod_{j\in\mathcal A}\bigl(1+|\mathcal T_j|\bigr),$$
each term $O(1)$ given the precomputed $\mathcal T_j$ (Lemma 1 of `07-aggregated.md`, cost
$O(K_j2^{K_j})$ per constraint: all $2^{K_j}$ breakpoints are visited, each non-positive one adding to
$K_j$ monomials; widths $1,2,4,\dots$ with $\beta_j=\tfrac12$ leave one positive breakpoint after
$2^{K_j}$ visits, so this part cannot be dropped). That $\eta_{\mathrm{agg}}$ does not need any of it is C-3:
$\frac1B\int_0^B F_S=1-\mathbb{E}[S]/B$ short-circuits the entire nested inclusion–exclusion.
$\qquad\blacksquare$

This is the formal justification for **demoting the closed form of $F_S$ (then the paper's Theorem 1, now Remark `rem:FS`) to an appendix** (referee
Major 4 and Question 1): it is a result of independent interest about the *law* of $S$, not a
prerequisite for the measure the paper proposes. In the code it survives as
`hardness_aggregated_fs` (guarded to $\le 12$ active constraints), retained as a bit-identical
cross-validation oracle for the linear path on small instances.

---

## What this corrects in the submitted manuscript

C-3 **retracts** the submitted manuscript's intractability narrative for the aggregated
engine. Specifically:

- `main.tex` L2392 (CVRP setup): *"each constraint carries a single uncertain term and the
  aggregated closed form (cost $2^m$ over $m\approx100$ constraints) is intractable, so $\eta$
  is computed by the sampling estimator"* — **false**. With $K_j=1$ the exact aggregated η is
  $O(m)$ by C-3; $2^m$ is the cost of the $F_S$ path (C-4), which η never needed. The sampling
  estimator on CVRP was justified by a non-existent obstruction; the revision must recompute
  the exact aggregated η there (referee Question 4) and re-justify sampling, if kept, only as a
  cross-check or for large-$K_j$ regimes (C-2).
- `main.tex` L2488 (CVRP scope paragraph): *"the aggregated closed form is intractable at
  $m\approx100$"* — **false**, same correction.

What *survives*, properly scoped: hardness in the per-constraint dimension $K_j$ (C-2) — the
honest version of the manuscript's "exponential term counts" gesture — and the exponential cost
of the explicit $F_S$ (C-4), now attached to the object that actually incurs it. These four
statements are the formal content that §4's "computation and complexity" title promised and the
submission never delivered (referee Major 4, last sentence).

## Notes for referee (E2-S10)

- C-2(b)'s citation was verified against the published text (Math. Programming 159, 2016);
  Corollary 1 is quoted verbatim above. If a reviewer prefers the conservative scope, the
  fallback wording is: "evaluating $F_{Z_j}$ is #P-hard (Dyer–Frieze 1988) and the natural
  exact routes to $\mathbb{E}[Z_j^+]$ inherit it" — but the stronger verified statement is
  available and should be used.
- The #P-hardness statements are about $K_j$ as part of the input. For the *fixed-dimension*
  regime ($K_j\le\bar K$ constant) the closed form is polynomial (indeed $O(m)$ for the whole
  weighted or aggregated measure), which is exactly the regime of the paper's experiments;
  the paper should state both sides.
- No Agda counterpart is planned: C-1/C-3/C-4 are structural term counts of formulas already
  mechanized or checked numerically, and C-2 is a literature reduction outside the
  `RealsWithIntegral` interface's scope.
