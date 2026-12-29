# 11 — Optimization over hardness: re-derivation record (E9-S10)

**Backlog:** E9-S10. **Status:** re-derived from scratch and adversarially verified
(2026-06-12); every displayed identity in `sections/optimization_over_hardness.tex` is covered
below and, where numerical, asserted by `experiments/eta_opt.py` (artifact
`experiments/results/eta_opt.json`, gate `tests/test_eta_opt.py`).
**Depends on:** `00-model.md`, `02-recovery.md` (mean-violation identity), `06-irwin-hall.md`.
**Process rule (R5):** no formula below is trusted because the draft asserted it; each was
re-derived independently, then checked by a hostile second pass (six independent verifier
agents + the author pass; findings log at the end).

Throughout: $Z_j(x)=a_j^\top x-b_j$ under $P_{\mathrm{ref}}$, $\phi_j(x)=\mathbb E[Z_j(x)^+]$,
$\hat g_j(x)=\overline a_j^\top x-\underline b_j$, $\beta_j=[\hat g_j]^+$,
$\eta_j=1-\phi_j/\beta_j$ for $\beta_j>0$ (mean-violation identity), $:=1$ otherwise; $x\ge0$.

---

> **Errata, 2026-12-27.** The statements in the paper changed; where this note disagrees, the paper
> holds. (a) KKT and prices need genuine uncertainty at $x^*$ on every row with $\hat g_j(x^*)\ge0$,
> not only on active ones. (b) Bisection assumes an exact feasibility oracle; cutting planes do not
> give one in finitely many cuts. (c) A ratio solution at $t^*=0$ does not rule out a finite optimum.
> (d) The conditional-row limit needs effective width bounded away from zero, and tightening an
> interval can lower $\eta$. Exact witnesses: `tests/test_errata.py`.

## 1. Convexity and the first-order oracle (Lemma `lem:opt-cvx`)

**(i) Convexity/finiteness.** For fixed $(a_j,b_j)$, $x\mapsto(a_j^\top x-b_j)^+$ is the
positive part of an affine function: convex. Expectation preserves convexity; the box is
compact so $\phi_j$ is finite on all of $\mathbb R^n$, hence continuous (finite convex
functions on $\mathbb R^n$ are locally Lipschitz). Not just on the orthant — only (iv) needs
$x\ge0$.

**(ii) Gradient.** $u\mapsto u^+$ is 1-Lipschitz, so coordinate difference quotients are
bounded by $\max(|\underline a_{ji}|,|\overline a_{ji}|)$ uniformly in step and realization.
Genuine uncertainty at the single point $x$ (Definition `def:genuine`) gives
$\Pr(Z_j(x)=0)=0$ ($Z_j(x)$ has a density: it is a convolution with at least one nondegenerate
uniform), so the a.s. pointwise limit of the quotient is $a_{ji}\mathbf 1\{Z_j(x)>0\}$ and
dominated convergence gives the $n$ partials $\partial_i\phi_j=\mathbb E[a_{ji}\mathbf
1\{Z_j>0\}]$. **Partials alone do not give differentiability**; the closing step is convex
analysis: a finite convex function with all partials at $x$ is differentiable at $x$
(Rockafellar 1970, Thm. 25.2). Hypothesis is pointwise — no neighborhood condition.
*Sanity check:* $a\sim U[0,1]$, $b=1$, $x>1$: $\phi(x)=(x-1)^2/(2x)$,
$\phi'(x)=\tfrac12-\tfrac1{2x^2}=\mathbb E[a\,\mathbf 1\{ax>1\}]=\int_{1/x}^1 a\,da$. ✓
*Numerical:* T1 (closed-form finite differences vs MC of $\mathbb E[a\mathbf 1\{Z>0\}]$,
max err < 8e-3 at 1.5e6 draws).

**(iii) Closed form and cost.** $\mathbb E[Z^+]=\beta-\int_0^\beta F$ (mean-violation
identity; both sides re-derived from $\mathbb E[Z^+]=\int_0^\beta\Pr(Z>t)\,dt$ using
$Z\le\beta$ a.s.). The draft claimed $\phi_j$ "piecewise polynomial in $x$" — **false**:
`eq:intF` carries the prefactor $1/(K_j!\,R_j\,(K_j{+}1))$ with $R_j(x)=\prod_k r_{jk}(x)$,
each width linear in $x$, so $\phi_j$ is piecewise **rational** (witness: the $(x-1)^2/(2x)$
above — the $1/x$ does not cancel). Kinks: each summand $[\cdot]_+^{K_j+1}$ is $C^{K_j}$ and
$K_j\ge1$ under genuine uncertainty, so the subset-breakpoint walls are harmless. The recipe's
true validity boundary: active-set changes at $x_i=0$ (a positive-width coordinate leaving the
expansion) and $\hat g_j=0$ (where $T=\beta_j$ kinks); at excluded points (ii) supplies the
gradient directly (it is $0$ at $\hat g_j<0$). Cost: term-by-term accumulation of the $K_j+2$
partials is $\Theta(K_j2^{K_j})$ ($\sum_J|J|=K_j2^{K_j-1}$); $\Theta(2^{K_j})$ holds via
adjoint accumulation on the subset tree $\tau_{J\cup\{k\}}=\tau_J+r_{jk}$ (one reverse pass),
plus $O(n+K_j)$ assembly — now stated in the proof.

**(iv) $\phi_j=0\iff\hat g_j\le0$ on $x\ge0$.** On the orthant, $\hat g_j$ is the essential
supremum of $Z_j$ (corner maximum; $P_{\mathrm{ref}}$ has full support), so
$\hat g_j\le0\iff Z_j\le0$ a.s. $\iff\phi_j=0$. **Off the orthant this fails** (witness:
$a\sim U[-1,1]$, $b=0$, $x=-1$: $\hat g=-1\le0$ but $\phi=\mathbb E[(-a)^+]=1/4$); the proof
now names where $x\ge0$ enters. Holds with or without genuine uncertainty.

## 2. Superlevel convexity and gluing (Theorem `thm:opt-quasiconcave`)

**Set identity** $\{\eta_j\ge\tau\}=\{\phi_j\le(1-\tau)\beta_j\}$ pointwise on both branches
($\beta_j>0$: mean-violation identity; $\beta_j=0$: $1\ge\tau$ and $0\le0$). Exact for all
$\tau\in[0,1]$, degenerate $Z_j$ included.

**Closedness** (was asserted, never proved): $\phi_j$ continuous (1.i) and
$\beta_j=[\hat g_j]^+$ continuous $\Rightarrow$ $S_j(\tau)$ is the orthant intersected with a
sublevel set of a continuous function. Note this does **not** route through continuity of
$\eta_j$ (which fails at the degenerate exactly-tight corner, Prop. `prop:continuity`); the
$\phi/\beta$ characterization sidesteps the corner.

**Gluing.** $S_j(\tau)=(\{\hat g_j\le0\}\cup\{\psi_\tau\le0\})\cap\mathbb R^n_+$ with
$\psi_\tau=\phi_j-(1-\tau)\hat g_j$ convex. Mixed segment $x_1$ (strong) → $x_2$ (exposed,
$\psi_\tau(x_2)\le0$ — forced by membership): $\hat g_j$ affine on the segment with a sign
change has a unique zero $x_0$; $\psi_\tau(x_0)=\phi_j(x_0)=0$ by (iv); convexity of
$\psi_\tau$ closes $[x_0,x_2]$; $[x_1,x_0]$ lies in the half-space. $\tau\notin[0,1]$ cases
trivial by boundedness. *Numerical:* T2 (500 random midpoints; explicit strong↔exposed
segment, 41 points).

## 3. RC(τ) (Theorem `thm:opt-rc`)

**(i)** Convex program (superlevel sets convex/closed; objective linear); nesting from the
implication $\eta_j\ge\tau'\Rightarrow\eta_j\ge\tau$ for $\tau\le\tau'$; $c^*$ nondecreasing.

**(ii) Soyster interpolation — the draft's proof had the two inequalities attributed
backwards** (caught independently by the author pass and the hostile pass). Correct argument:
*nesting* gives $c^*(\tau)\le c^*_{\mathrm{Soyster}}$ (the Soyster set has $\eta_j\equiv1$, so
it sits inside every feasible set — consistent with the worked numbers approaching 156,050
from below); *Soyster-feasibility of the accumulation point* gives $\ge$ in the limit.
Supporting steps now explicit: convention $\inf\emptyset=+\infty$; infeasible-case bookkeeping
(infeasibility at some $\tau_k$ forces an empty Soyster set: both sides $+\infty$);
attainment by Weierstrass (nonempty closed subsets of compact $X$); membership of the
accumulation point via closedness of each $S_j(t)$, $t<1$ fixed, plus
$\bigcap_{t<1}S_j(t)=\{\hat g_j\le0\}$ (recovery). Continuity of $\eta_j$ is never needed.
*Numerical:* T3 (c*(τ) = 90,333 / 130,555 / 153,498 / 155,795 at τ = .5/.9/.99/.999 vs
Soyster 156,050, gap 0.16%).

**(iii) Layer-cake and cuts.** $wZ\le Z^+$ pointwise for $0\le w\le1$ (both bounds used:
$w\le1$ on $\{Z>0\}$, $w\ge0$ on $\{Z\le0\}$); equality at $w^*=\mathbf 1\{Z>0\}$. The
semi-infinite linear system represents $S_j(\tau)$ **only on $\{\hat g_j\ge0\}$** ($w\equiv0$
row fails on $\{\hat g_j<0\}$). **New result (R5):** although a generic fixed-$w$ row can cut
off strongly feasible points, every row the separation oracle *generates* is globally valid
on $S_j(\tau)$. Proof re-derived twice: at a violated $\hat x$ with $\hat g_j(\hat x)>0$,
$Z^+\le\hat g_j\mathbf 1\{Z>0\}$ pointwise (uses $x\ge0$) gives
$\phi_j(\hat x)\le\hat g_j(\hat x)\,p$ with $p=\Pr(Z_j(\hat x)>0)$, and violation
$\phi_j(\hat x)>(1-\tau)\hat g_j(\hat x)$ forces $p>1-\tau$; then for $\hat g_j(x)\le0$:
$\mathbb E[Z_j(x)w^*]\le\hat g_j(x)\,p\le(1-\tau)\hat g_j(x)$ (last step: $\hat g_j(x)\le0$,
$p>1-\tau$). Hence $S_j(\tau)$ — a union of two convex pieces — admits an **exact closed-form
separation oracle**, which also repairs the maximin feasibility subproblems and the integer
remark. *Numerical:* T6 second check (cut built at $\hat x=(70,0,0,0,0)$, $p=0.858$,
$\eta(\hat x)=0.571<\tau=0.8$; separates $\hat x$, valid on 300 sampled points of both
branches).

**(iv) KKT and envelope.** Lagrangian re-derived with explicit signs:
$c=\sum_j\lambda_j[(1-\tau_j)\overline a_j-\nabla\phi_j(x^*)]-A_X^\top\mu$, $\mu\ge0$ on
active rows of $X$ (the draft's "+ (rows of X)" had unspecified sign). Hypotheses now stated:
(a) CQ — a point with, per $j$, $\hat g_j<0$ **or** $\psi_{\tau_j}<0$; note a strongly
feasible point **fails functional Slater for $\psi$** ($\psi_\tau(\bar x)=-(1-\tau)\hat
g_j(\bar x)>0$ when $\hat g_j(\bar x)<0$) but qualifies through the first branch — this
corrects the R5 plan's suggested Slater statement; (b) activity $\eta_j(x^*)=\tau_j<1$ forces
$\hat g_j(x^*)>0$ automatically, so the $[\cdot]^+$ kink is locally inactive and the active
constraint is the smooth $\psi_{\tau_j}\le0$; genuine uncertainty at $x^*$ gives the gradient.
Envelope $\partial c^*/\partial\tau_j=\lambda_j\hat g_j(x^*)\ge0$ via
$\partial\psi_{\tau_j}/\partial\tau_j=\hat g_j$, stated **under uniqueness of optimizer and
multipliers**, both. Together with the regularity above this is sufficient, not necessary: $\min -x$ on
$[0,2]\times[1,2]$ with $Z=x-2U$ and $y$ free has value $-4(1-\tau)$ near $\tau=\tfrac34$, differentiable
although the plan is not unique. Without uniqueness not even one-sided derivatives are guaranteed when
$X$ is unbounded: $\min -x$ on $[0,\infty)\times[1,\infty)$ with $Z=x-1+yU$, $\tau=\tfrac12$ has the strict
point $(\tfrac12,1)$, $\lambda=2$ unique and every $(1,y)$ optimal, but for $0<\tau<\tfrac12$ the points
$x=1+y(\tfrac1{2\tau}-1)$ are feasible and the value is $-\infty$. A unique $\lambda$ alone is not enough
on compact $X$ either: $\min -x$ on $[0,2]\times[1,2]$, $Z=x-1+yU$,
$U\sim U[0,1]$, $\tau=\tfrac12$ has $\lambda=2$ unique, every $(1,y)$ optimal, and one-sided
derivatives $4$ and $2$ in $\tau$, $-1$ and $-2$ in the half-width. Nonnegativity: $\lambda_j>0$ needs activity, which forces $\hat g_j(x^*)>0$.
*Numerical:* T5 (corner: inequality direction confirmed; interior: ratios equalize to 0.12%).

## 4. Maximin (Theorem `thm:opt-maximin`)

Compactness of $X$ added to the statement — **the "only if" of $\tau^*=1\iff$ strong
feasibility is false for unbounded $X$** (witness found by the hostile pass: one constraint
$Z=a_1x_1-x_2$, $a_1\sim U[-1,1]$, $X=\{x\ge0:x_1-x_2=1\}$: $\hat g\equiv1$, no Soyster
point, yet $\eta=1-1/(4x_1)\to1$). With $X$ compact: attainment + the $\tau^*=1$ case via
nested closed sets and the finite-intersection property, then recovery. Bisection: $k$ exact
feasibility tests bracket $\tau^*$ to width $2^{-k}$ (monotonicity from nesting; initial
bracket valid by $\eta\ge0$). **Bisection is not by itself a Soyster certificate** (dyadic
queries below 1 cannot distinguish $\tau^*=1$ from $\tau^*=1-\delta$); the certificate is the
$\tau=1$ feasibility problem, which is exactly the Soyster **LP** — appended as such.
Feasibility subproblems are solvable by cutting planes via the globally-valid generated cuts
of 3(iii). *Numerical:* T4 (loose budget: $\tau^*=1.0000$; tight budget: $\tau^*=0.9572$).

## 5. Ratio maximization (Theorem `thm:opt-ratio`)

**Domain correction:** positivity of the denominator $\sum_j\hat g_j$ does **not** follow
from nondegeneracy (witness: $a\in[1,2]$, $b=2$ certain, $x=1$: genuinely uncertain,
$\hat g=0$). The theorem now works on $X^{\circ+}=X^\circ\cap\{\sum_j\hat g_j>0\}$ and
handles the all-tight face ($\eta_{\mathrm{agg}}=1$, LP-checkable) separately. On the slab,
$\beta_j=\hat g_j$ so $\eta_{\mathrm{agg}}=1-\sum\phi_j/\sum\hat g_j$ by the aggregate
mean-violation identity. **Charnes–Cooper:** $\mathrm{cone}(X^{\circ+})=\{(y,t):t>0,\,y/t\in
X^{\circ+}\}$ now defined, minimization over its closure (recession rays at $t=0$), bijection
$x\mapsto(x,1)/\sum_j\hat g_j(x)$, recovery $x^*=y^*/t^*$ valid when $t^*>0$, with the
condition that $X^{\circ+}$ be nonempty and compact giving $t^*\in[1/\max\sum\hat g,\,1/\delta]$. Perspective identity
$t\,\phi_j(y/t)=\mathbb E[(a_j^\top y-tb_j)^+]$ re-derived (positive homogeneity of
$(\cdot)^+$); convexity in $(y,t)$ = perspective of a convex function. **Dinkelbach:** needs
the compact slab and $q_k$-iterates well-defined ($\sum\hat g>0$); superlinear convergence is
Schaible 1976 (web-verified: *Management Science* 22(8):868–873), cited; Dinkelbach 1967
cited at the scheme. **Criticality-ratio law** re-derived from
$\nabla(\phi/\hat g)=(\nabla\phi-(1-\eta)\overline a)/\hat g$ (quotient rule +
mean-violation identity) and the KKT of min $\phi/\hat g$ on the budget face: ratios
$(\mathbb E[a_i\mathbf 1\{Z>0\}]-(1-\eta^*)\overline a_i)/c_i$ constant on $\{x_i^*>0\}$,
"$\ge$" at zero coordinates (signs traced through the positive factor $\hat g(x^*)$).
Hypotheses now explicit: budget active, $c>0$, $\eta_j(x^*)<1$, genuine uncertainty at $x^*$,
no other rows of $X$ active. NP-hardness sentence scoped: sum-of-ratios is NP-hard *already
for affine ratios* (Freund–Jarre; Schaible–Shi); no hardness claim for the $\eta$ instances.
*Numerical:* T5 (farmer corner inequality; microgrid-regime interior equalization 0.12%).

## 6. Dual prices (Remark `rem:opt-duals`)

All prices below assume the optimal plan and the multipliers are both unique (sufficient, not necessary; see 3(iv)).

- **Marginal cost:** the envelope gives $\partial c^*/\partial\tau_j=\lambda_j\hat g_j(x^*)$,
  so the *product* — dimensionless in the target, comparable across constraints — is the
  marginal price of protection; $\lambda_j$ alone prices a unit of $\mathbb E[Z_j^+]$ in
  constraint units. (Draft called $\lambda_j$ itself the marginal cost: corrected.)
- **Gradient anchors:** $\nabla\phi_j=\Pr(Z_j>0)\,\mathbb E[a_j\mid Z_j>0]$. Limits
  re-derived: violation certain ⇒ midpoint (nominal) row; violation impossible ⇒ 0; as
  $\hat g_j\downarrow0$ the *conditional* row → Soyster row in the coordinates carried by
  $x$ while the weight → 0 — **the gradient never tends to the Soyster row** (draft prose
  corrected).
- **Width prices:** with $a_{jk}=c_{jk}+r_{jk}U_k$, $U_k\sim U[-1,1]$,
  $\partial\phi_j/\partial r_{jk}=x_k\,\mathbb E[U_k\mathbf 1\{Z_j>0\}]\ge0$ since
  $\mathbb E[U\mathbf 1\{U>t\}]\ge0$ for any mean-zero $U$ and every threshold (split at
  $t\ge0$ / $t<0$). Differentiating `eq:intF` in $r_{jk}$ stays $\Theta(2^{K_j})$.
- **Bertsimas–Sim boundary:** piecewise-*algebraic* (rational; clearing the positive
  denominator $R_j$ gives polynomial pieces), not piecewise-polynomial as drafted.

## 7. Integer + DR remark

- "Linear rows are valid cuts" was an **overclaim** (the $w\equiv0$ row $\hat g_j\ge0$ cuts
  off every Soyster point); replaced by the globally-valid *generated* cuts of 3(iii) —
  branch-and-cut applies with exact separation.
- DR pointer: $\sup_{dQ/dP\le\kappa}\mathbb E_Q[Z^+]=\mathrm{CVaR}_{1-1/\kappa}(Z^+)$
  (Rockafellar–Uryasev representation $\min_q\{q+\kappa\,\mathbb E[(Z^+-q)^+]\}$, jointly
  convex in $(x,q)$); vanishes iff $\hat g\le0$ ($\phi\le\phi^\kappa\le\kappa\phi$), so the
  superlevel/RC(τ)(i)–(ii)/maximin theorems transfer; "verbatim" weakened — part (iii)'s
  reweighting class becomes $\{0\le w\le\kappa,\ \mathbb E[w]\le1\}$, $w^*=\kappa\mathbf
  1\{Z>q^*\}$. Full development: Phase 2 (E11), `12-dr.md`.

---

## R6 re-derivations (E13-A2 / E13-B1 / E13-B2, 2026-06-12)

**B1 Step-6 remark — the plan's drafted nonconvexity claim is FALSE; no witness exists.**
The R6 plan drafted a remark asserting that for a normalizer "not vanishing on the
strong-feasibility boundary (e.g. a positive affine $h$)" the analogue of $S_j(\tau)$ —
$\{\hat g_j\le0\}\cup\{\phi_j\le(1-\tau)h\}$ — loses convexity ("the mixed-segment argument
fails ... convexity of the union is no longer guaranteed"). Re-derivation: with $C=\{\phi_j\le
(1-\tau)h\}$ convex (sublevel of the convex $\phi_j-(1-\tau)h$) and $h\ge0$ on
$\{\hat g_j=0\}$, every mixed segment's crossing point $x_0$ satisfies
$\phi_j(x_0)=0\le(1-\tau)h(x_0)$, so $x_0\in C$ and convexity of $C$ carries $[x_0,x_2]
\subseteq C$ — **the union is convex**. Stronger: for $h>0$ everywhere, $A=\{\hat g_j\le0\}
\subseteq C$ (since $\phi_j=0$ there), so the superlevel set is the single convex sublevel set
$C$ and no union arises at all; with the case-split score the same chord argument
($\psi_h(x_0)=-(1-\tau)h(x_0)<0$ strictly, $\psi_h(x_2)\le0$, convex-below-chord) closes the
mixed segment. Hence the plan's anticipated fallback applies: the committed
Remark `rem:opt-gluing` states the truthful content — exogenous normalizers make convexity
*immediate* (one-piece sublevel sets); the theorem's content is that convexity *survives* the
vanishing denominator, the crossing-point equality $0=0$ being the load-bearing step; what
endogeneity buys is calibration and the dial, not convexity. T8 was NOT added (the plan
permits it only for a found counterexample; none exists).

**A2 endogenous-ICC sentence — the drafted recovery contrast is not clean.** The plan's
draft: "an exogenous-ρ ICC feasible set is convex but cannot recover strong feasibility at
any finite ρ, while RC(τ) reaches Soyster exactly in the limit τ→1." Re-derivation:
$\{\phi_j\le\rho\}\downarrow\{\phi_j\le0\}=\{\hat g_j\le0\}$ as $\rho\downarrow0$ — the
exogenous family also reaches the Soyster set at its budget endpoint, exactly as RC(τ) does
at $\tau=1$; at interior parameters both contain Soyster strictly. The committed sentence
keeps the true distinctions: endogeneity (budget $(1-\tau)\beta_j(x)$ scales with the
solution's own exposure), the dimensionless bounded dial with exact endpoints uniform across
constraints, and the geometry (the endogenous budget vanishes on the boundary, making the
superlevel set a two-branch union whose convexity is the gluing rather than a one-piece
sublevel argument). The plan's own AC ("no claim that ICC sets are non-convex") is honored.

**B2 oracle cut constant — re-derived.** The generated cut is
$\mathbb E[w^*Z_j(\vec x)]\le(1-\tau_j)\hat g_j(\vec x)$ with $w^*=\mathbf 1\{Z_j(\bar
x)>0\}$. Expanding both sides in $\vec x$: LHS $=\mathbb E[a_jw^*]^\top\vec x-\mathbb
E[b_jw^*]=\nabla\phi_j(\bar x)^\top\vec x-\mathbb E[b_j\mathbf 1\{Z_j(\bar x)>0\}]$; RHS
$=(1-\tau_j)(\overline a_j^\top\vec x-\underline b_j)$. Collecting:
$(\nabla\phi_j(\bar x)-(1-\tau_j)\overline a_j)^\top\vec x\le\mathbb E[b_j\mathbf 1\{Z_j(\bar
x)>0\}]-(1-\tau_j)\underline b_j$ — exactly the (c) coefficients of the three-case oracle
spec now displayed in Theorem `thm:opt-rc`(iii). ✓

## R7 re-derivation (E14-P3, 2026-06-12): the extracted gluing lemma

**Lemma `lem:opt-gluing`.** $D\subseteq\mathbb R^n$ convex, $h:D\to\mathbb R$ affine,
$\psi:D\to\mathbb R$ convex, $\psi\le0$ on $\{x\in D:h(x)=0\}$. Then
$\{h\le0\}\cup\{\psi\le0\}$ (within $D$) is convex.

*Fresh derivation.* Same-member segments: $\{h\le0\}\cap D$ is a halfspace intersected with a
convex set; $\{\psi\le0\}\cap D$ is a convex sublevel set. Mixed segment, WLOG $h(x_1)\le0<
h(x_2)$ (so $x_2\notin\{h\le0\}$ forces $x_2\in\{\psi\le0\}$): $t\mapsto h((1-t)x_1+tx_2)$ is
affine from $\le0$ to $>0$, hence has a **unique** zero $t_0$ ($t_0=0$ iff $h(x_1)=0$; for
$h(x_1)<0$ the affine map is injective on the relevant range), giving $x_0\in D$ (convexity of
$D$) with $h(x_0)=0$, so $\psi(x_0)\le0$ by hypothesis. On $[x_1,x_0]$, $h$ is affine with both
endpoint values $\le0$, hence $\le0$ throughout; on $[x_0,x_2]$, $\psi$ is convex with both
endpoint values $\le0$, hence $\le0$ throughout (below the chord). ∎

*Application audit (the refactor changes nothing).* In Theorem `thm:opt-quasiconcave`:
$D=\mathbb R^n_+$ (convex ✓), $h=\hat g_j$ (affine ✓), $\psi=\psi_\tau=\phi_j-(1-\tau)\hat g_j$
(convex by lem:opt-cvx(i) ✓); the lemma's hypothesis is supplied by **lem:opt-cvx(iv) and
nothing else** (on $\{\hat g_j=0\}\cap\mathbb R^n_+$: $\phi_j=0$, so $\psi_\tau=0\le0$), per
the plan's Do-NOT requirement. The previous inline Step-5 argument is the lemma's proof
specialized to these data — no hypothesis was added or dropped; closedness and the
exposed-branch equivalence are untouched. Numerical coverage unchanged: harness T2
(500 random midpoints + the explicit strong↔exposed segment) and `check_proofs.check_gluing`
(30 segments) both exercise exactly this statement.

## Findings log (hostile verification pass, 2026-06-12)

Six independent verifier agents (one per result) + cross-reference and bibliography auditors;
workflow `r5-s10-verify-opt-section`. Material findings, all resolved in the section text:

| # | Where | Severity | Finding | Resolution |
|---|-------|----------|---------|------------|
| 1 | lem(ii) proof | gap | partials ≠ differentiability | Rockafellar Thm 25.2 step added |
| 2 | lem(iii) proof | **error** | "piecewise polynomial in x" false (rational) | corrected + witness recorded |
| 3 | lem(iii) cost | gap | chain rule alone gives Θ(K2^K) | adjoint-accumulation argument added |
| 4 | lem(iv) | nit | $x\ge0$ usage unstated; fails off-orthant | named in proof |
| 5 | thm-quasiconcave | gap | closedness asserted, not proved | continuity-of-$\phi,\beta$ argument added |
| 6 | thm-quasiconcave | nit | orthant dropped in set-builders; crossing-point uniqueness; τ∉[0,1] | all fixed |
| 7 | thm-rc(ii) proof | **error** | ≤/≥ attributed to wrong sources (backwards) | corrected; attainment + ∅-convention added |
| 8 | thm-rc(iii) | gap | fixed-w rows invalid on strong branch; "cutting-plane" overreach | generated-cut global validity proven (new result) |
| 9 | thm-rc(iv) | gap | no CQ; "+ (rows of X)" sign; envelope needs uniqueness | regular optimum defined; signs explicit; uniqueness stated |
| 10 | thm-maximin | **error** | "iff" false for unbounded X (explicit counterexample); bisection not an exact certificate | compactness added; τ=1 Soyster LP appended |
| 11 | thm-ratio | **error** | denominator positivity ≠ nondegeneracy | $X^{\circ+}$ + all-tight face exclusion |
| 12 | thm-ratio | gap | cone(X°) undefined; recovery/attainment; Dinkelbach domain + missing cites | defined; closure + $t^*$ bounds; Dinkelbach1967 + Schaible1976 cited |
| 13 | rem-duals | **error** | ∇φ does not tend to the Soyster row | factorized prose; conditional-row limit |
| 14 | rem-duals | gap | λ_j mislabeled as the marginal cost | product $\lambda_j\hat g_j$ is the price |
| 15 | closing remark | **error** | fixed rows as global MILP cuts cut off Soyster points | generated cuts only |
| 16 | xrefs | nit | `prop:perconstraint` undefined; hardcoded "Definition 1"; missing lem:mvi cite; notation $\bar a$/x vs $\overline a$/$\vec x$ | all reconciled |
| 17 | numbers | nit | 0.25% spread stale vs artifact (0.12%); proto filename | regenerated from artifact |

Also corrected against the R5 plan itself: the plan's proposed Slater condition ("strictly
feasible point with $\eta_j>\tau_j$; exists whenever X contains a strongly feasible point") is
wrong as stated for the functional form — a strongly feasible point has $\psi_\tau>0$ — and is
replaced by the two-branch CQ above.

Bibliography: all six new entries web-verified against publishers (Charnes–Cooper 1962;
Schaible 1974; Freund–Jarre 2001; Schaible–Shi 2003; Dinkelbach 1967; Rockafellar–Uryasev
2000 — note: keep *Journal of Risk* 2(3); some indexes misreport vol. 3), plus Schaible 1976
and Rockafellar 1970 added during hardening.
