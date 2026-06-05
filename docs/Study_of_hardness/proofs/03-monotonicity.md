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
> $s>s_j^\ast:=(-\mu_j)^+/H_j$ where $\beta_j(s)=\mu_j+sH_j>0$ (for $s\le s_j^\ast$, $\beta_j=0$ and
> $\eta_j\equiv 1$). Then $\eta_j(s)$ is differentiable and
> $$\operatorname{sign}\,\eta_j'(s)=-\operatorname{sign}(\mu_j).$$
> Hence:
> - **$\mu_j\le 0$ (nominal feasible):** $\eta_j$ is **non-increasing** in $s$. So
>   $\mathcal V(s_1)\subseteq\mathcal V(s_2)\Rightarrow\eta_j(s_2)\le\eta_j(s_1)$ — *enlarging the
>   box never increases hardness.*
> - **$\mu_j>0$ (nominal infeasible):** $\eta_j$ is **non-decreasing** in $s$ — the inequality
>   **reverses**.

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

Equivalently $\operatorname{sign}\eta_j'(s)=-\operatorname{sign}(\mu_j)$. $\qquad\blacksquare$

The single geometric fact doing the work is $D\le\sup D=H$: **the worst case anchors the top of
the support**, so growing the spread can only pull probability mass *down* from $\beta$ when the
center is below $0$, raising expected satisfaction is impossible there.

### Boundary at $s=s_j^\ast$

For $s\le s_j^\ast$, $\widehat\beta_j(s)\le 0$ and $\eta_j\equiv1$. At $s_j^\ast$ the function is
continuous: as $s\downarrow s_j^\ast$, $\beta\downarrow0$ and $\mathbb{E}[Z^+]\downarrow0$ with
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
- `check_monotonicity` — the **weighted** engine: $\operatorname{sign}\eta_j' = -\operatorname{sign}\mu_j$
  on single constraints, and $H=\sum_j p_j\eta_j$ non-increasing on nominally-feasible
  multi-constraint instances (the theorem above);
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
