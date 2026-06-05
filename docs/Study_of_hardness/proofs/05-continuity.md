# 05 — Proposition: continuity in the data (E2-S06)

**Backlog:** E2-S06. **Status:** draft, pending internal referee pass (E2-S10).
**Depends on:** `00-model.md`, `02-recovery.md` (Lemma 0, MVI), `06-irwin-hall.md` (CDF form).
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

**Lemma B ($\mathbb{E}[Z_j^+]$ continuous).** The map $\theta\mapsto\mathbb{E}[Z_j^+]$ is continuous
on all of $\Theta$.

*Proof.* Write $\mathbb{E}[Z_j^+]=\int_0^{\infty}\Pr(Z_j>t)\,dt=\int_0^{\widehat\beta_j^{\,+}}\bigl(1-F_{Z_j}(t)\bigr)\,dt$
(using $Z_j\le\widehat\beta_j$, so the integrand vanishes for $t>\widehat\beta_j$). By the
generalized Irwin–Hall lemma (`06-irwin-hall.md`), on $\{\widehat\beta_j>0\}$
$$F_{Z_j}(t)=\frac{1}{K!\,R(\theta)}\sum_{J}(-1)^{|J|}[\,t-\tau_J(\theta)\,]_+^{K},$$
where the breakpoints $\tau_J(\theta)$ and the widths/products $R(\theta)$ depend continuously on
$\theta$ (they are continuous functions of the interval endpoints and $\vec x$). The integrand
$(t,\theta)\mapsto 1-F_{Z_j}(t)$ is jointly continuous, and the upper limit
$\widehat\beta_j^{\,+}(\theta)$ is continuous (Lemma A); continuity of a parametric integral with
continuous integrand and continuous limits gives continuity of $\mathbb{E}[Z_j^+]$ on
$\{\widehat\beta_j>0\}$. On $\{\widehat\beta_j\le 0\}$, $Z_j\le 0$ so $\mathbb{E}[Z_j^+]=0$; and as
$\widehat\beta_j\downarrow0$ the integral $\int_0^{\widehat\beta_j^+}(1-F)\to0$ (vanishing domain,
bounded integrand), matching the value $0$. So $\mathbb{E}[Z_j^+]$ is continuous across the
boundary too. $\qquad\square$

(Degenerate-width care: when some random widths vanish, `build_distribution` folds them into the
deterministic offset and $K$ drops; the resulting $F_{Z_j}$ is the lower-$K$ Irwin–Hall form, and
$\mathbb{E}[Z_j^+]$ varies continuously through that reduction because both one-sided limits equal
the value of the reduced distribution. This is the only place the piecewise structure of `K` shows.)

---

## Theorem (Continuity of η)

Let $A_j=\{\theta:\widehat\beta_j(\theta)>0\}$ (constraint $j$ can be violated) and
$D_j=\{\theta:\widehat\beta_j(\theta)=0\ \text{and}\ L_j(\theta)=0\}$ (the violation $Z_j$ is a.s.
the single point $0$ — zero effective width *and* exactly tight). Then:

1. **On $A_j$**, $\eta_j$ is continuous (indeed piecewise real-analytic): $\eta_j=1-\mathbb{E}[Z_j^+]/\beta_j$
   is a ratio of continuous functions (Lemmas A–B) with nonzero denominator.
2. **On $\{\widehat\beta_j<0\}$**, $\eta_j\equiv1$, trivially continuous.
3. **At a boundary point $\widehat\beta_j=0$ with $L_j<0$** (strong feasibility, non-degenerate),
   $\eta_j$ extends continuously with value $1$: as $\widehat\beta_j\downarrow0$,
   $$\frac{\mathbb{E}[Z_j^+]}{\beta_j}=\frac1{\widehat\beta_j}\int_0^{\widehat\beta_j}\!\bigl(1-F_{Z_j}(t)\bigr)dt\ \longrightarrow\ \bigl(1-F_{Z_j}(0^+)\bigr)=0,$$
   because $L_j<0$ forces $F_{Z_j}(0)=\Pr(Z_j\le0)\to1$ (the mass above $0$ vanishes with the
   shrinking top of the support). Hence $\eta_j\to1$, the convention value.
4. **The only discontinuities lie in $\bigcup_j D_j$.** There $Z_j\equiv0$: the constraint has no
   effective uncertainty and is exactly tight. $\eta_j$ is set to $1$ by convention, but the limit
   along a *proportional collapse* — single uniform $Z_j\sim U[-c\,\widehat\beta_j,\ \widehat\beta_j]$
   with $\widehat\beta_j\downarrow0$ at fixed shape $c>0$ — equals
   $1-\frac{1}{2(c+1)}$, a shape-dependent constant $<1$, not $1$ (for $c=1$ this is $\tfrac34$).
   So $\eta_j$ is genuinely discontinuous on $D_j$.

Consequently $\eta$ (weighted or aggregated, a continuous combination of the $\eta_j$) is
**continuous on $\Theta\setminus\bigcup_j D_j$** — i.e. everywhere except the measure-zero set of
totally degenerate, exactly-tight constraints. $\qquad\blacksquare$

> **Worked discontinuity.** $Z\sim U[-\widehat\beta,\widehat\beta]$ gives $\mathbb{E}[Z^+]=\widehat\beta/4$,
> so $\eta=1-\frac14=\tfrac34$ for *every* $\widehat\beta>0$; the limit as $\widehat\beta\downarrow0$
> is $\tfrac34\ne1$. Meanwhile $Z\sim U[-1,\widehat\beta]$ gives
> $\eta=1-\frac{\widehat\beta}{2(1+\widehat\beta)}\to1$. Both verified in `check_continuity`. The
> two approaches to the same corner point $(\widehat\beta=0)$ disagree — the signature of the $D_j$
> discontinuity.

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
- The "$L_j<0\Rightarrow F_{Z_j}(0)\to1$" step reuses the support lemma flagged in `02-recovery.md`;
  state it once and cite.
