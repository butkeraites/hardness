# 02 — Proposition: strong-feasibility endpoint / limits (E2-S03)

> R4-cleanup renaming: the paper's Prop. 3 is now titled "Strong-feasibility endpoint" (the
> claim recovers only the strong class at $\eta=1$; $\eta\in(0,1)$ does NOT classify weak
> feasibility). With (A5) now mandating $p_j>0$ (see 00-model.md), the "positively-weighted"
> hedges below are vacuous but kept harmlessly — every constraint is positively weighted.

**Backlog:** E2-S03. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`. **Mechanized by:** E3-S10 (`formal/Theorems/Recovery.agda`).

> **Proposition (Recovery).** Under the standing assumptions of `00-model.md`, for fixed
> $\vec{x}\ge 0$:
> 1. **(Upper limit, attained.)** $\eta(\vec{x})=1$ iff $\vec{x}$ is **strongly feasible**
>    (every constraint satisfied across all of $\mathcal{V}$). For the aggregated form this is
>    "for all $j$"; for the weighted form, "for all $j$ with $p_j>0$".
> 2. **(Lower limit, infimum.)** $\eta(\vec{x})\ge 0$ always, and, for fixed positive weights,
>    $\eta(\vec{x})\to 0$ iff for every $j$ eventually $\beta_j>0$ and $Z_j^+/\beta_j\to1$ in mean
>    (aggregated form: $S/B\to1$ in mean). Absolute concentration is not the criterion:
>    $U[n,n+1]$ gives $1/(2n+2)\to0$, $U[0,1/n]$ stays at $1/2$. For genuinely interval uncertainty (positive widths) $\eta(\vec{x})>0$
>    strictly; $\eta=0$ is attained only in the degenerate point-mass limit.

The proof rests on a single reformulation, the **mean-violation identity**, which also drives
monotonicity (`03-monotonicity.md`).

---

## Lemma 0 (mean-violation identity)

Fix a constraint $j$ with $\beta:=\beta(\vec{x})_j>0$, and let $Z:=Z_j(\vec{x},\cdot)$ be its
violation, so that $\beta=\sup_{\vec v\in\mathcal V} Z=\operatorname{ess\,sup} Z$ (the supremum of
the continuous $Z$ over the compact box is attained), hence $Z\le\beta$ a.s. Then

$$\boxed{\;\eta_j(\vec{x}) \;=\; \int_0^1 F_Z(\alpha\beta)\,d\alpha \;=\; 1-\frac{\mathbb{E}[Z^+]}{\beta}\;}\tag{MVI}$$

where $Z^+=\max\{Z,0\}$.

*Proof.* Write $F_Z(t)=\mathbb{E}[\mathbf 1\{Z\le t\}]$ and apply Fubini–Tonelli (the integrand is
bounded, $\alpha\in[0,1]$):
$$\eta_j=\int_0^1\mathbb{E}\bigl[\mathbf 1\{Z\le\alpha\beta\}\bigr]d\alpha
=\mathbb{E}\!\left[\int_0^1\mathbf 1\{\alpha\beta\ge Z\}\,d\alpha\right].$$
For a fixed realization, since $\beta>0$ the inner integral is
$\int_0^1\mathbf 1\{\alpha\ge Z/\beta\}\,d\alpha$. As $Z\le\beta$ we have $Z/\beta\le 1$, so this
equals $1$ if $Z\le 0$ and $1-Z/\beta$ if $0<Z\le\beta$; both cases are $1-Z^+/\beta$. Taking
expectations gives (MVI). $\qquad\blacksquare$

Since $0\le Z^+\le\beta$ a.s., (MVI) immediately re-proves $\eta_j\in[0,1]$ (cf. `01-boundedness.md`),
and exposes $\eta_j$ as **one minus the expected violation, normalized by the worst-case violation**.

> **Cross-reference — paper Lemma 1 (`lem:mvi`), the load-bearing lemma.** (MVI) is stated in
> the manuscript as **Lemma 1** (label `lem:mvi`). It is the load-bearing lemma of the whole
> theory: recovery (this note), width-monotonicity (`03-monotonicity.md`), the $O(m)$
> aggregated engine (`07-aggregated.md`, `09-complexity.md` C-3), and the sampling bridge
> (`08-mc-consistency.md`) all run through it. It also pins down exactly *what* hardness is —
> a **two-number sufficiency**: $\eta_j$ depends on the law of $Z_j$ **only through the pair
> $(\mathbb{E}[Z_j^+],\,\beta_j)$**; two violation laws with the same truncated mean and the
> same worst case are **indistinguishable to $\eta$**, no matter how different their shapes,
> tails, or quantiles. Hardness is therefore *one minus the expected positive violation, normalized by
> the worst-case violation* (under the uniform reference measure (A3)–(A4)) — not a functional
> of the entire violation distribution. This sentence is quoted by the manuscript reframe of
> the abstract and §1 (referee Major 1): the paper must claim the normalization, calibration,
> and exactness — not "integrates the entire distribution".

> Numerically corroborated to Monte-Carlo error in `check_proofs.py` (`check_identity`).

---

## Proof of Part 1 — the upper limit $\eta=1$

**Aggregated form.** $\eta=1$ iff $B=0$ (the $B>0$ branch gives $\frac1B\int_0^B F_S<1$ whenever
$F_S<1$ on a set of positive measure, which holds because $S=\sum_j Z_j^+$ has $F_S(t)<1$ for
$t<B$ when some $\beta_j>0$). And $B=\sum_j\beta_j=0$ iff every $\beta_j=0$ iff
$\widehat\beta(\vec{x})_j\le 0$ for all $j$ iff $g(\vec{x},\vec{v})_j\le 0$ for all $\vec v\in\mathcal V$
and all $j$ — i.e. **strong feasibility**.

**Weighted form.** $\eta=\sum_j p_j\eta_j$ is a convex combination of the $\eta_j\in[0,1]$, so
$\eta=1$ iff $\eta_j=1$ for every $j$ with $p_j>0$. For such a $j$:
- if $\beta_j=0$: $\eta_j=1$ by convention (constraint $j$ strongly feasible);
- if $\beta_j>0$: by (MVI), $\eta_j=1\iff\mathbb{E}[Z_j^+]=0\iff Z_j\le 0$ a.s. But
  $\sup Z_j=\beta_j>0$ and $Z_j$ has a density positive up to $\beta_j$ (sum of uniforms with
  positive widths), so $\Pr(Z_j>0)>0$ and $\mathbb{E}[Z_j^+]>0$ — contradiction. Hence
  $\beta_j>0$ is impossible when $\eta_j=1$.

So $\eta=1$ iff $\beta_j=0$ for all positively-weighted $j$, i.e. all weighted constraints are
strongly feasible. $\qquad\blacksquare$

## Proof of Part 2 — the lower limit $\eta\to 0$

Nonnegativity is `01-boundedness.md`. For the limit, take the non-degenerate constraints
($\beta_j>0$). By (MVI), $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$, and since $0\le Z_j^+\le\beta_j$,
$$\eta_j=0\iff\mathbb{E}[Z_j^+]=\beta_j\iff\mathbb{E}[\beta_j-Z_j^+]=0\iff Z_j^+=\beta_j\text{ a.s.}\iff Z_j=\beta_j\text{ a.s.}$$
(the last step uses $\beta_j>0$). That is, $\eta_j=0$ iff the violation is **almost surely equal
to its worst case** — a point mass at $\beta_j$, the zero-uncertainty/fully-violated degenerate
limit. For genuine interval uncertainty $Z_j$ is non-degenerate with a density, so
$\mathbb{E}[Z_j^+]<\beta_j$ strictly and $\eta_j>0$.

Consequently $\eta\to 0$ iff $Z_j^+/\beta_j\to1$ in mean for every constraint (weighted form,
positive weights), resp. $S/B\to1$ in mean (aggregated form; single rows need not saturate).
Thus $0$ is the **infimum** of $\eta$, approached as the violations rigidify at their worst case
but attained only in the limit. $\qquad\blacksquare$

## Interpretation (the feasibility dichotomy)

$\eta$ interpolates the interval-LP feasibility classes:

| Regime | $\beta_j$ | $\mathbb{E}[Z_j^+]$ | $\eta_j$ |
|---|---|---|---|
| Strongly feasible (satisfied $\forall\vec v$) | $0$ | $0$ | $1$ (attained) |
| Weakly feasible (satisfied for some $\vec v$) | $>0$ | $\in(0,\beta_j)$ | $\in(0,1)$ |
| Rigidly infeasible (violated by full $\beta_j$ a.s.) | $>0$ | $\to\beta_j$ | $\to 0$ (infimum) |

This is precisely the η→1 = full protection / η→0 = fragile reading recorded for the sampling
engine, now derived for the closed form. The middle row is where η does its real work — it
*resolves* the weak-feasibility class that the binary strong/weak label collapses (the basis of
hypothesis H2, E6-S02).

## Notes for referee (E2-S10)

- The "$\beta_j>0\Rightarrow\Pr(Z_j>0)>0$" step uses that $Z_j$ has a density positive up to its
  support's right endpoint. This holds for a sum of $\ge1$ uniforms of positive width (Lemma in
  `06-irwin-hall.md`); flag if we want it stated as a separate support lemma for E3.
- $\eta=0$ being only an infimum (not attained under genuine uncertainty) should be stated
  explicitly in §4 of the paper, to avoid implying a feasible-with-uncertainty solution can reach
  exactly $0$.
