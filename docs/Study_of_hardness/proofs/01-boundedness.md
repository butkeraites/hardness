# 01 — Proposition: boundedness $\eta(\vec{x})\in[0,1]$ (E2-S02)

**Backlog:** E2-S02. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md` (all notation and assumptions (A1)–(A5)).
**Mechanized by:** E3-S09 (`theorem-bounded`).

> **Proposition (Boundedness).** Under the standing assumptions of `00-model.md`, for every
> fixed $\vec{x}\ge 0$ the hardness satisfies
> $$0 \;\le\; \eta(\vec{x}) \;\le\; 1$$
> in **both** the weighted form (η-w) and the aggregated form (η-a). Moreover $\eta(\vec{x})=1$
> whenever every constraint is strongly feasible ($\beta(\vec{x})_j=0$ for all $j$), and the
> bounds are tight.

The only facts used are: $F$ is a CDF (so $0\le F\le 1$), monotonicity and the unit bound of
the integral, and that $\eta$ is a convex combination over a simplex. These are precisely the
record fields `∫-mono`, `∫-nonneg`, `∫-bounded-1` of `RealsWithIntegral`, which is why the
proof mechanizes with zero axioms.

---

## Lemma 1 (CDF bracket)

For any real random variable $Z$ with CDF $F_Z(t)=\Pr(Z\le t)$, one has $0\le F_Z(t)\le 1$ for
all $t\in\mathbb{R}$.

*Proof.* $F_Z(t)$ is a probability, hence in $[0,1]$. $\qquad\blacksquare$

## Lemma 2 (normalized CDF integral is in $[0,1]$)

Let $F:\mathbb{R}\to[0,1]$ be any function with $0\le F\le 1$ on $[0,\beta]$, and let $\beta>0$. Then
$$0 \;\le\; \frac{1}{\beta}\int_0^{\beta} F(t)\,dt \;\le\; 1.$$

*Proof.* By $0\le F(t)$ and monotonicity of the integral (record field `∫-nonneg` applied on
$[0,\beta]$),
$$\int_0^{\beta} F(t)\,dt \;\ge\; \int_0^{\beta} 0\,dt \;=\;0.$$
By $F(t)\le 1$ and monotonicity (`∫-mono`, or `∫-bounded-1` on the rescaled domain),
$$\int_0^{\beta} F(t)\,dt \;\le\; \int_0^{\beta} 1\,dt \;=\;\beta.$$
Dividing the chain $0\le\int_0^\beta F\le\beta$ by $\beta>0$ gives the claim. $\qquad\blacksquare$

> The hypothesis $\beta>0$ is essential: division by $\beta$ is undefined at $\beta=0$, which is
> exactly why the degenerate case is split off below with the convention $\eta_j:=1$.

## Lemma 3 (convex combination preserves $[0,1]$)

If $u_1,\dots,u_m\in[0,1]$ and $p\in\Delta^{m-1}$ (i.e. $p_j\ge 0$, $\sum_j p_j=1$), then
$\sum_{j=1}^m p_j u_j\in[0,1]$.

*Proof.* Nonnegativity: $p_j\ge 0$ and $u_j\ge 0$ give $\sum_j p_j u_j\ge 0$. Upper bound: from
$u_j\le 1$ and $p_j\ge 0$,
$$\sum_{j=1}^m p_j u_j \;\le\; \sum_{j=1}^m p_j\cdot 1 \;=\; \sum_{j=1}^m p_j \;=\; 1. \qquad\blacksquare$$

---

## Proof of the Proposition — weighted form (η-w)

Fix $\vec{x}\ge 0$. For each constraint $j$ we show $\eta_j(\vec{x})\in[0,1]$ by the dichotomy
of `00-model.md` §4.

- **Degenerate, $\beta(\vec{x})_j=0$.** By convention $\eta_j(\vec{x})=1\in[0,1]$.

- **Non-degenerate, $\beta(\vec{x})_j>0$.** Here
  $\eta_j(\vec{x})=\frac{1}{\beta_j}\int_0^{\beta_j}F_{Z_j}(t)\,dt$. By Lemma 1, $F_{Z_j}$ takes
  values in $[0,1]$; apply Lemma 2 with $F=F_{Z_j}$, $\beta=\beta(\vec{x})_j$ to get
  $\eta_j(\vec{x})\in[0,1]$.

  *(Equivalent route from the primitive form (η).)* Without the change of variables,
  $\eta_j(\vec{x})=\int_0^1 F_{Z_j}(\alpha\beta_j)\,d\alpha$. The integrand lies in $[0,1]$ by
  Lemma 1, so by `∫-nonneg` and `∫-bounded-1` over $[0,1]$ the value lies in $[0,1]$ directly —
  no division needed. This route is the cleaner one to mechanize and is robust at $\beta_j=0$.

In both cases $\eta_j(\vec{x})\in[0,1]$. Since $p\in\Delta^{m-1}$ by (A5), Lemma 3 with
$u_j=\eta_j(\vec{x})$ yields $\eta(\vec{x})=\sum_j p_j\eta_j(\vec{x})\in[0,1]$. $\qquad\blacksquare$

## Proof of the Proposition — aggregated form (η-a)

Let $B=\sum_{j=1}^m\beta(\vec{x})_j$. Since each $\beta(\vec{x})_j\ge 0$ (by (β)), $B\ge 0$.

- **$B=0$.** Then every $\beta(\vec{x})_j=0$, so by convention $\eta(\vec{x})=1\in[0,1]$.

- **$B>0$.** $S=\sum_{j=1}^m Z_j^+$ is a non-negative random variable, so $F_S(t)=\Pr(S\le t)$ is
  a CDF; by Lemma 1 it lies in $[0,1]$. Apply Lemma 2 with $F=F_S$, $\beta=B$:
  $$\eta(\vec{x})=\frac{1}{B}\int_0^{B}F_S(t)\,dt\in[0,1]. \qquad\blacksquare$$

## Tightness and the equality cases

The bounds are attained, so $[0,1]$ cannot be shrunk:

- **$\eta=1$ (perfect robustness).** If every constraint is strongly feasible
  ($\widehat\beta(\vec{x})_j\le 0$ for all $j$), then all $\beta_j=0$, and both forms give
  $\eta(\vec{x})=1$ by convention. Conversely, in the non-degenerate weighted form $\eta_j=1$
  forces $\frac1{\beta_j}\int_0^{\beta_j}F_{Z_j}=1$, i.e. $F_{Z_j}\equiv 1$ a.e. on $[0,\beta_j]$
  — the violation never exceeds $0$ with positive scale, the boundary of strong feasibility.
  (The exact "$\eta\to1$ iff strongly feasible" statement is the subject of `02-recovery.md`,
  E2-S03.)
- **$\eta\to 0$ (full fragility).** If $F_{Z_j}(t)\to 0$ for $t\in[0,\beta_j)$ — the violation
  almost surely exceeds the whole brittleness scale — then $\eta_j\to 0$; weighting by any
  $p\in\Delta^{m-1}$ keeps $\eta\to 0$. Handled in full in `02-recovery.md`.

These confirm $0$ and $1$ are both achieved, so the proposition is tight.

---

## Notes for referee (E2-S10)

- The proof uses **only** $0\le F\le 1$ and integral monotonicity/bounds — no continuity or
  differentiability of $F$. This keeps the dependency cone inside the four `∫`/order fields of
  `RealsWithIntegral`, so E3-S09 needs no postulate.
- The degenerate split $\beta_j=0\Rightarrow\eta_j:=1$ is a *definition*, not a limit; the limit
  statement ($\eta_j\to1$ as $\beta_j\downarrow 0$) belongs to continuity (E2-S06). Flag if we
  want them unified.
- Check the aggregated case wants $F_S$ as a genuine CDF on $S\ge0$; we rely only on
  $0\le F_S\le1$, which holds for any CDF, so the inclusion–exclusion closed form (E2-S08) is
  *not* needed for boundedness. Good separation of concerns.
