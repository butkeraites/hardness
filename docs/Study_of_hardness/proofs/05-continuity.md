# 05 — Proposition: continuity in the data (E2-S06)

**Backlog:** E2-S06. **Status:** rewritten R4-cleanup (coupling + dominated convergence; the
former Irwin–Hall route was fragile near degenerate ranges, where $R(\theta)=\prod_k r_k$
vanishes — exactly the regime a continuity proof must cover).
**Depends on:** `00-model.md`, `02-recovery.md` (Lemma 0, MVI). The CDF form
(`06-irwin-hall.md`) is *not* used by this proof; it remains the computational tool.
**Mechanized by:** E3-S13 (`formal/Theorems/Continuity.agda`, the XL story).

The AC asks for continuity of η in $(\vec x,\text{interval endpoints})$ on $\{\beta_j>0\}$, and a
characterization of the $\beta_j=0$ boundary. We get both, plus an honest identification of the
**single degenerate locus** where continuity genuinely fails.

Throughout, the "data" is the tuple $\theta=(\vec x,\underline a,\overline a,\underline b,\overline b)$
ranging over $\Theta=\{\vec x\ge 0,\ \underline a\le\overline a,\ \underline b\le\overline b\}$.

---

## Two continuous building blocks

Define, for each constraint $j$, the support endpoints of the violation $Z_j$ (with $\vec x\ge0$):
$$\widehat\beta_j(\theta)=\sum_i\overline a_{ji}x_i-\underline b_j=\sup Z_j,\qquad
L_j(\theta)=\sum_i\underline a_{ji}x_i-\overline b_j=\inf Z_j,$$
and $\beta_j=\widehat\beta_j^{\,+}$. (Here $\underline a_{ji}x_i$ is the lower end because $x_i\ge0$.)

**Lemma A ($\beta_j$ continuous).** $\widehat\beta_j$ is a polynomial (bilinear) in $\theta$, hence
continuous; $\beta_j=\max\{\widehat\beta_j,0\}$ is continuous as the max of two continuous functions.
$L_j$ is likewise continuous. $\qquad\square$

**Lemma B ($\mathbb{E}[Z_j^+]$ continuous, by coupling + dominated convergence).** The map
$\theta\mapsto\mathbb{E}[Z_j^+]$ is continuous on all of $\Theta$.

*Proof.* **Coupling.** Realize every parameter value on one probability space: let
$V_1,\dots,V_n,V_{n+1}$ be i.i.d. $U[0,1]$, fixed once, and set
$$Z_j(\theta)=\sum_{i=1}^n\Bigl(\underline a_{ji}x_i+(\overline a_{ji}-\underline a_{ji})\,x_i\,V_i\Bigr)
-\Bigl(\underline b_j+(\overline b_j-\underline b_j)\,V_{n+1}\Bigr),$$
which has the model's law for every $\theta$ (the RHS sign convention only relabels
$V_{n+1}\mapsto 1-V_{n+1}$). For each fixed realization of the $V$'s, $\theta\mapsto
Z_j(\theta)$ is a polynomial map, so $\theta_n\to\theta$ implies $Z_j(\theta_n)\to
Z_j(\theta)$ surely, hence almost surely. **Domination.** On a bounded neighborhood of
$\theta$ the coefficients are uniformly bounded, so $|Z_j(\theta_n)|\le M$. Since $z\mapsto
z^+$ is continuous, $Z_j(\theta_n)^+\to Z_j(\theta)^+$ a.s., and dominated convergence gives
$\mathbb{E}[Z_j(\theta_n)^+]\to\mathbb{E}[Z_j(\theta)^+]$. $\qquad\square$

> No closed-form expression enters: in particular not the Irwin–Hall normalizer
> $R(\theta)=\prod_k r_k$, which vanishes as any range degenerates — the regime where the old
> parametric-integral route needed delicate $K$-drop bookkeeping. Under the coupling, degenerate
> widths are just coefficients equal to zero; nothing is piecewise.

---

## Theorem (Continuity of η)

Let $A_j=\{\theta:\widehat\beta_j(\theta)>0\}$ (constraint $j$ can be violated) and
$D_j=\{\theta:\widehat\beta_j(\theta)=0\ \text{and}\ L_j(\theta)=0\}$ (the violation $Z_j$ is a.s.
the single point $0$ — zero effective width *and* exactly tight). Then:

1. **On $A_j$**, $\eta_j$ is continuous (indeed piecewise real-analytic): $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$
   is a ratio of continuous functions (Lemmas A–B) with nonzero denominator.
2. **On $\{\widehat\beta_j<0\}$**, $\eta_j\equiv1$, trivially continuous.
3. **At a boundary point $\widehat\beta_j=0$ with $L_j<0$** (strong feasibility, non-degenerate),
   $\eta_j$ extends continuously with value $1$. Since some range is positive ($L_j<0$ with
   $\widehat\beta_j=0$ forces positive total width), $Z_j(\theta)$ has a density, so
   $\Pr(Z_j(\theta)=0)=0$ and $t=0$ is a continuity point of its CDF; a.s. convergence (Lemma B's
   coupling) gives convergence in distribution, hence
   $\Pr(Z_j(\theta_n)>0)\to\Pr(Z_j(\theta)>0)=0$. For $\theta_n$ with $\beta_j(\theta_n)>0$,
   the elementary bound $\mathbb{E}[Z^+]=\mathbb{E}[Z\,\mathbf 1\{Z>0\}]\le\beta\,\Pr(Z>0)$
   gives $1-\eta_j(\theta_n)\le\Pr(Z_j(\theta_n)>0)\to0$; for $\theta_n$ with
   $\beta_j(\theta_n)=0$, $\eta_j=1$ by convention. Either way $\eta_j(\theta_n)\to1$.
4. **The only discontinuities lie in $\bigcup_j D_j$.** There $Z_j\equiv0$: the constraint has no
   effective uncertainty and is exactly tight. $\eta_j$ is set to $1$ by convention, but the limit
   along a *proportional collapse* — single uniform $Z_j\sim U[-c\,\widehat\beta_j,\ \widehat\beta_j]$
   with $\widehat\beta_j\downarrow0$ at fixed shape $c>0$ — equals
   $1-\frac{1}{2(c+1)}$, a shape-dependent constant $<1$, not $1$ (for $c=1$ this is $\tfrac34$).
   So $\eta_j$ is genuinely discontinuous on $D_j$.

Consequently the **weighted** $\eta=\sum_j p_j\eta_j$ — a finite convex combination of
functions continuous off $\bigcup_j D_j$ — is **continuous on
$\Theta\setminus\bigcup_j D_j$**, everywhere except the measure-zero set of totally
degenerate, exactly-tight constraints. The **aggregated** variant is *not* a combination of the
$\eta_j$ and needs its own two lines: where $B=\sum_j\beta_j>0$,
$\eta_{agg}=1-\sum_j\mathbb{E}[Z_j^+]/B$ is a ratio of continuous functions (Lemmas A–B) with
nonzero denominator; at a boundary point with $B(\theta)=0$, every constraint is at its own
boundary, and if none lies in $D_j$ the bound
$1-\eta_{agg}(\theta_n)=\sum_j\mathbb{E}[Z_j^+]/B\le\max_j\Pr(Z_j>0)\to0$ (each term by
the Case-3a argument; strictly-feasible constraints contribute $0$) gives
$\eta_{agg}\to1$, the convention value. So $\eta_{agg}$ is likewise continuous off
$\bigcup_j D_j$. $\qquad\blacksquare$

> **Worked discontinuity.** $Z\sim U[-\widehat\beta,\widehat\beta]$ gives $\mathbb{E}[Z^+]=\widehat\beta/4$,
> so $\eta=1-\frac14=\tfrac34$ for *every* $\widehat\beta>0$; the limit as $\widehat\beta\downarrow0$
> is $\tfrac34\ne1$, the value at $Z\equiv0$. Along the certain rows $Z\equiv\varepsilon$ the same
> corner is approached with $\eta=0$. (By contrast $Z\sim U[-1,\widehat\beta]$ gives
> $\eta=1-\frac{\widehat\beta}{2(1+\widehat\beta)}\to1$, but it tends to $U[-1,0]$, a different,
> non-degenerate point.)

## Characterization of the $\beta_j=0$ boundary (the AC's request)

The boundary $\{\widehat\beta_j=0\}$ splits cleanly by the lower endpoint $L_j$:

| Boundary point | Meaning | $\eta_j$ behavior |
|---|---|---|
| $\widehat\beta_j=0,\ L_j<0$ | strongly feasible, real uncertainty | **continuous**, $\eta_j=1$ |
| $\widehat\beta_j=0,\ L_j=0$ ($D_j$) | no uncertainty, exactly tight, $Z_j\equiv0$ | **discontinuous** (approach-dependent) |

So η is continuous on the entire physically meaningful region — any configuration with genuine
interval uncertainty in its binding constraints. The discontinuity is confined to deterministic,
exactly-tight constraints, a degenerate corner that interval uncertainty (positive widths)
never occupies.

## Notes for referee (E2-S10)

- **Honest scope for the paper.** §4 should state continuity *on $\{\widehat\beta_j>0\}\cup\{\widehat\beta_j<0\}\cup\{\widehat\beta_j=0,L_j<0\}$*
  and flag $D_j$ as the degenerate exception, rather than claim unconditional continuity. The
  proportional-collapse counterexample ($\eta\equiv3/4$) is the proof it cannot be removed.
- For E3-S13 (the XL story) this is the **hardest** mechanization: it needs the parametric-integral
  continuity (Lemma B) over the Agda integral (E3-S03). If E3-S03's `∫` does not yet expose a
  dominated-convergence / continuity-of-parametric-integral lemma, E3-S13 should be scoped to the
  *boundedness-style* algebraic facts and the continuity theorem flagged in `POSTULATES.md` as the
  one analytic result pending — consistent with the E3-S13 AC's escape hatch.
- The boundary step now runs through $\Pr(Z_j>0)\to0$ at a continuity point of the limit CDF
  (atomless because some range is positive), replacing the former
  "$L_j<0\Rightarrow F_{Z_j}(0)\to1$" closed-form step.
