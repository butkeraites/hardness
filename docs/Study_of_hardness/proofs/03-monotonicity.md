# 03 — Proposition: monotonicity in uncertainty width (E2-S04)

**Backlog:** E2-S04. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`, `02-recovery.md` (Lemma 0, the mean-violation identity).
**Mechanized by:** E3-S11 (`formal/Theorems/Monotone.agda`), using `sup-mono` + `∫-mono`.

The backlog states the informal claim "$\mathcal V_1\subset\mathcal V_2\Rightarrow\eta_2\le\eta_1$"
(enlarging the uncertainty set does not increase hardness). The AC asks us to *identify the exact
monotonicity and any edge conditions*. We find the precise statement and a **genuine sign
condition**: the inequality holds for **nominally feasible** solutions and **reverses** for
nominally infeasible ones.

---

## The right notion of "more uncertainty"

A bare set inclusion $\mathcal V_1\subseteq\mathcal V_2$ of boxes lets the interval **midpoints
move**, which changes the mean violation and muddies any clean statement. The meaningful
"increasing uncertainty" operation fixes the nominal model and grows the half-widths. So we
parameterize a **centered enlargement**:

For each uncertain coefficient, keep the interval midpoint $c$ fixed and scale the half-width $h$
by $s\ge 0$: $[\,c-sh,\;c+sh\,]$. Write $\mathcal V(s)$ for the resulting box;
$s_1\le s_2\Rightarrow\mathcal V(s_1)\subseteq\mathcal V(s_2)$, and $\mathcal V(1)$ is the nominal
instance. Under this family, for constraint $j$ and fixed $\vec x\ge0$,

$$Z_j(s)=\mu_j+s\,D_j,\qquad \mathbb{E}[Z_j(s)]=\mu_j\ \text{(constant in }s),\qquad \sup D_j=H_j>0,$$

where $\mu_j=\sum_i c^{a}_{ji}x_i-c^{b}_j$ is the **nominal (midpoint) violation** and $D_j$ is the
mean-zero centered fluctuation (a sum of symmetric uniforms on $[-h_kx,\,h_kx]$ etc.), whose
supremum $H_j=\sum_i h^{a}_{ji}x_i+h^{b}_j$ is the half-width sum. The worst case is
$\widehat\beta_j(s)=\mu_j+sH_j$, and $\beta_j(s)=(\mu_j+sH_j)^+$.

> $\mu_j\le 0$ means the **nominal/midpoint realization satisfies constraint $j$** — the relevant
> case, since we score candidate solutions that are feasible for the nominal data.

## Proposition (monotonicity with sign condition)

> Fix $\vec x\ge 0$ and constraint $j$, and consider the centered family above on the range
> $s>s_j^\ast:=(-\mu_j)^+/H_j$ where $\beta_j(s)=\mu_j+sH_j>0$ (if $\mu_j\le0$, then for
> $s\le s_j^\ast$, $\beta_j=0$ and $\eta_j\equiv 1$; if $\mu_j>0$, then $s_j^\ast=0$, $\beta_j(0)=\mu_j>0$
> and $\eta_j(0)=0$). Then $\eta_j(s)$ is differentiable and
> $$\operatorname{sign}\,\eta_j'(s)=\operatorname{sign}(\mu_j).$$
> Hence:
> - **$\mu_j\le 0$ (nominal feasible):** $\eta_j$ is **non-increasing** in $s$. So
>   $\mathcal V(s_1)\subseteq\mathcal V(s_2)\Rightarrow\eta_j(s_2)\le\eta_j(s_1)$ — *enlarging the
>   box never increases hardness.*
> - **$\mu_j>0$ (nominal infeasible):** $\eta_j$ is **non-decreasing** in $s$ — the inequality
>   **reverses**.
>
> Moreover: for $\mu_j=0$ the sign law reads $\eta_j'\equiv 0$ — $\eta_j(s)$ is **constant** in
> $s$ (see *Boundary case $\mu_j=0$* below); and for $\mu_j\ne 0$ the monotonicity is **strict**
> on the interval-LP family (see *Strictness of the sign law* below).

### Proof

On $s>s_j^\ast$ we have $\beta:=\beta_j(s)=\mu+sH>0$ (drop the $j$). By Lemma 0 (MVI),
$$\eta_j(s)=1-g(s),\qquad g(s)=\frac{\varphi(s)}{\beta(s)},\quad \varphi(s):=\mathbb{E}\bigl[(\mu+sD)^+\bigr],\ \ \beta(s)=\mu+sH.$$
By dominated convergence ($|D|$ bounded), $\varphi$ is differentiable with
$\varphi'(s)=\mathbb{E}\bigl[D\,\mathbf 1\{\mu+sD>0\}\bigr]$. Then
$$g'(s)=\frac{\varphi'(s)\,\beta(s)-\varphi(s)\,H}{\beta(s)^2},$$
so $\operatorname{sign} g'(s)=\operatorname{sign}\,N(s)$ with $N(s):=\varphi'(s)\beta(s)-H\varphi(s)$.
Expand, writing $\mathbf 1=\mathbf 1\{\mu+sD>0\}$ and $(\mu+sD)^+=(\mu+sD)\mathbf 1$:
$$
N=(\mu+sH)\,\mathbb{E}[D\mathbf 1]-H\,\mathbb{E}[(\mu+sD)\mathbf 1]
=\mu\,\mathbb{E}[D\mathbf 1]+sH\,\mathbb{E}[D\mathbf 1]-H\mu\,\mathbb{E}[\mathbf 1]-sH\,\mathbb{E}[D\mathbf 1].
$$
The $sH\,\mathbb{E}[D\mathbf 1]$ terms cancel, leaving
$$N=\mu\bigl(\mathbb{E}[D\mathbf 1]-H\,\mathbb{E}[\mathbf 1]\bigr)=\mu\,\mathbb{E}\bigl[(D-H)\,\mathbf 1\{\mu+sD>0\}\bigr].$$
**Crux:** $D\le H=\sup D$ pointwise, so $(D-H)\le 0$ and therefore the expectation
$E:=\mathbb{E}[(D-H)\mathbf 1\{\mu+sD>0\}]\le 0$. Thus $N=\mu\cdot E$, and since $\eta_j=1-g$ we
have $\eta_j'=-g'$ with $\operatorname{sign}g'=\operatorname{sign}N$. Reading off the two cases:
- $\mu\le 0$: $N=\mu\cdot E\ge 0\Rightarrow g'\ge 0\Rightarrow \eta_j'\le 0$ — **non-increasing**;
- $\mu>0$: $N=\mu\cdot E\le 0\Rightarrow g'\le 0\Rightarrow \eta_j'\ge 0$ — **non-decreasing**.

Equivalently $\operatorname{sign}\eta_j'(s)=\operatorname{sign}(\mu_j)$ (wherever $E\ne0$;
$\eta_j'=-\mu E/\beta^2$ and $E\le0$, so $\eta_j'$ carries the sign of $\mu$). $\qquad\blacksquare$

The single geometric fact doing the work is $D\le\sup D=H$: **the worst case anchors the top of
the support**, so growing the spread can only pull probability mass *down* from $\beta$ when the
center is below $0$, raising expected satisfaction is impossible there.

### Boundary case $\mu_j=0$ (η constant in $s$)

When the midpoint violation is exactly zero, the sign statement silently absorbs a degenerate
but instructive case (referee Minor 3): the two homogeneous pieces of the ratio scale together,
$$\varphi(s)=\mathbb{E}\bigl[(sD)^+\bigr]=s\,\mathbb{E}[D^+],\qquad
\beta_j(s)=s\,\sup D=sH,$$
so for every $s>s_j^\ast=0$
$$\eta_j(s)=1-\frac{s\,\mathbb{E}[D^+]}{sH}=1-\frac{\mathbb{E}[D^+]}{H},$$
i.e. $\eta_j(s)$ is **constant** in $s$.
This is consistent with the sign law ($\operatorname{sign}\eta_j'=\operatorname{sign}(0)=0$),
and it is genuinely attained: a constraint exactly tight at the nominal data has an $\eta_j$
that widening cannot move. The paper's Prop. 3 statement must say this explicitly rather than
let the sign convention absorb it.

### Strictness of the sign law

As displayed, $\operatorname{sign}\eta_j'(s)=\operatorname{sign}(\mu_j)$ is an *identity of
signs* only when the factor
$$E(s)\;:=\;\mathbb{E}\bigl[(D-H)\,\mathbf 1\{\mu_j+sD>0\}\bigr]$$
is **nonzero**; if $E(s)=0$ then $N=\mu_j E(s)=0$ and the displayed identity degenerates to the
weak inequality $\eta_j'(s)=0$ (referee Minor 3). The strict statement is:
$$\eta_j'(s)\;=\;-\,\frac{\mu_j\,E(s)}{\beta_j(s)^2},\qquad
\text{strictly monotone}\iff \mu_j\ne 0\ \text{and}\ E(s)\ne 0.$$

**On the interval-LP family the strictness condition holds automatically** wherever
$\beta_j(s)>0$ and $D$ is non-degenerate — which is exactly the proposition's standing setup,
since $H_j>0$ forces at least one positive half-width, making $D$ a non-degenerate sum of
uniforms with a density:

1. *The indicator event has positive probability.* $\sup(\mu_j+sD)=\mu_j+sH=\beta_j(s)>0$, and
   the generalized Irwin–Hall density of $D$ is strictly positive in a left neighborhood of the
   right endpoint $H$ of its support (`06-irwin-hall.md`; the same support fact used in
   `02-recovery.md`). Hence $\Pr(\mu_j+sD>0)>0$.
2. *$D<H$ on that event, up to a null set.* $D$ has a density, so $\Pr(D=H)=0$ and $D-H<0$
   almost surely.

Together, $(D-H)\mathbf 1\{\mu_j+sD>0\}$ is $\le 0$ a.s. and strictly negative on a set of
positive probability, so $E(s)<0$ **strictly**. Therefore $\eta_j'(s)<0$ strictly for
$\mu_j<0$, and $\eta_j'(s)>0$ strictly for $\mu_j>0$, on the whole range $s>s_j^\ast$. The only
degenerate escape would be a zero-width constraint ($H_j=0$), which the setup excludes (and for
which $\eta_j$ is trivially the step function of the deterministic sign of $\mu_j$).

### No feasibility assumption (referee Minor 3, Minor 4)

Nothing in the proof uses feasibility of $\vec x$ — neither nominal, weak, nor strong. Only
$\vec x\ge 0$ is consumed (assumption (A1)/(A1′) of `00-model.md`), and only to anchor
$H_j=\sup D_j$ at the box corner. Indeed, **$\mu_j>0$ *is* the nominally-infeasible case**, and
the sign law covers it as a first-class citizen: $\eta_j$ is (strictly) *increasing* in the
width there — widening the box gives an infeasible midpoint more scenarios in which the
constraint happens to hold. So the proposition needs no "for every feasible $\vec x$"
qualifier; the paper's §4 statements should be phrased "for every $\vec x\ge 0$", which also
licenses scoring nominally infeasible candidates in the experiments (e.g. the microgrid plans),
and is the mechanism behind the Block-B "η increases with δ" cells (referee Major 5).

### Boundary at $s=s_j^\ast$

For $\mu_j>0$ there is no crossing ($\beta_j(0)=\mu_j>0$). For $\mu_j=0$, $s_j^\ast=0$ and $\eta_j$
jumps from $1$ to its constant value ($3/4$ for $sU[-1,1]$). For $\mu_j<0$ and $s\le s_j^\ast$,
$\widehat\beta_j(s)\le 0$ and $\eta_j\equiv1$, and at $s_j^\ast>0$ the function is continuous: as $s\downarrow s_j^\ast$, $\beta\downarrow0$ and $\mathbb{E}[Z^+]\downarrow0$ with
$\mathbb{E}[Z^+]/\beta\to0$, so $\eta_j\to1$, matching the degenerate convention. Thus for
$\mu_j\le0$, $\eta_j(\cdot)$ is non-increasing on all of $[0,\infty)$ (flat at $1$, then
descending). (Continuity at $s_j^\ast$ is the E2-S06 continuity result; assumed here.)

## Aggregation to $\eta$

**Weighted.** $\eta(s)=\sum_j p_j\eta_j(s)$. If every positively-weighted constraint is nominally
feasible ($\mu_j\le0$), each $\eta_j$ is non-increasing, so $\eta$ is non-increasing:
$\mathcal V(s_1)\subseteq\mathcal V(s_2)\Rightarrow\eta(s_2)\le\eta(s_1)$. Mixed signs give no
unconditional direction (the reversal is real, not an artifact).

**Aggregated — monotonicity is FALSE in general.** The aggregated functional is, by the aggregate
mean-violation identity (`07-aggregated.md`),
$$\eta_{\mathrm{agg}}(s)=1-\frac{\mathbb{E}[S(s)]}{B(s)}=1-\frac{\sum_j\mathbb{E}[Z_j(s)^+]}{\sum_j\beta_j(s)},$$
a **ratio of sums**, *not* a convex combination of the per-constraint ratios $\eta_j$. Term-wise
monotonicity therefore does **not** transfer: $\sum_j\mathbb{E}[Z_j^+]/\sum_j\beta_j$ is a
$\beta_j(s)$-weighted average of the ratios $\mathbb{E}[Z_j^+]/\beta_j$, and as $s$ grows the
weights $\beta_j(s)=\mu_j+sH_j$ shift at different rates $H_j$; that re-weighting can move the
aggregate the opposite way from every component. Consequently $\eta_{\mathrm{agg}}$ is **not
monotone in width even when every $\mu_j\le0$**: it can dip and then rise.

> **Counterexample (reproduced numerically).** Over nominally-feasible ($\mu_j\le0$)
> multi-constraint instances under centered enlargement, $\approx40\%$ violate aggregated
> monotonicity (`check_proofs.py::check_monotonicity_aggregated`); e.g. a 2-variable, 3-constraint
> instance gives $\eta_{\mathrm{agg}}(s)=1.00,0.94,0.91,0.89,\mathbf{0.90},0.915,0.919,\dots$ — a clear
> minimum followed by an increase. So **width-monotonicity is a property of the *weighted* engine
> only**; the aggregated engine does not have it, and the paper must not claim it does.

## Numerical corroboration

`check_proofs.py` checks both engines:
- `check_monotonicity` — the **weighted** engine: $\operatorname{sign}\eta_j' = \operatorname{sign}\mu_j$
  on single constraints (asserted both as monotone direction along a width grid AND as a
  central finite-difference sign check of the displayed formula — R4 corrective), and
  $H=\sum_j p_j\eta_j$ non-increasing on nominally-feasible multi-constraint instances
  (the theorem above);
- `check_monotonicity_aggregated` — confirms the **aggregated** engine is *not* monotone
  (counterexamples exist among nominally-feasible instances), locking in the negative result so a
  future "fix" to the engine is not mistaken for a bug.

## Notes for referee (E2-S10)

- **This corrects the informal backlog claim, twice.** "$\mathcal V_1\subset\mathcal V_2\Rightarrow\eta_2\le\eta_1$"
  is true **only (a) for the weighted engine and (b) on the nominally-feasible region**
  ($\mu_j\le0$). It fails on both counts otherwise: the sign flips for $\mu_j>0$, and the
  **aggregated engine is not monotone at all** (ratio of sums; $\approx40\%$ empirical violation
  even with all $\mu_j\le0$, §"Aggregation"). The paper §4 statement must (i) scope to the weighted
  engine and (ii) carry the $\mu_j\le0$ hypothesis. An adversarial audit (2026-06-05) caught the
  aggregated case being silently assumed monotone while CI only tested the weighted single-constraint
  path — exactly the gap the E2-before-E3 sequencing and the verify-everything discipline exist to catch.
- The proof needs only: (i) MVI, (ii) $\sup D=H$, (iii) differentiation under the expectation.
  For E3-S11 the cleaner mechanizable route may be a **coupling / stochastic-dominance** argument
  (couple $Z_j(s_1)$ and $Z_j(s_2)$ on the same uniforms) rather than differentiation, since the
  Agda integral (E3-S03) may not yet support differentiation under $\mathbb{E}$. Flag for the E3
  owner: decide derivative-form vs. coupling-form before mechanizing.
- Open: a clean characterization for *non-centered* enlargements $\mathcal V_1\subseteq\mathcal V_2$
  (midpoints free). Conjecture: holds whenever the enlargement does not move any midpoint past $0$
  in the violation; left for E2-S04 follow-up.
