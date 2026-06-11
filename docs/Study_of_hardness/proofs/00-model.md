# 00 — Model & Assumptions (E2-S01)

**Backlog:** E2-S01. **Status:** draft, pending internal referee pass (E2-S10).
**Source of truth for:** every proof in `proofs/*.md` and every Agda theorem in `formal/`.

This note fixes the objects, domains, and standing assumptions that all subsequent
hardness proofs share. It is the single premise every later document cites; if any
proof needs an assumption not listed here, that assumption is added here first and the
dependent proofs are re-reviewed.

Notation is kept **identical** to `main.tex` §3 (`\eqref{hardness}`, `\eqref{hardness_lp}`)
and to the closed-form code in `hardness_fechado.py`, so that paper ↔ proof ↔ code ↔ Agda
all denote the same objects (notation lock is E3-S08 / E1-S04).

---

## 1. The OPUU frame

We work in the *Optimization Problem Under Uncertainty* (OPUU) frame of `main.tex` §3.1.
An instance fixes:

- decision variables $\vec{x}\in\mathbb{R}^n$;
- uncertain parameters $\vec{v}\in\mathbb{R}^q$;
- a non-empty **uncertainty set** $\mathcal{V}\subset\mathbb{R}^q$;
- a constraint map $g:\mathbb{R}^n\times\mathbb{R}^q\to\mathbb{R}^m$, written in **$\le 0$ form**:
  constraint $j$ is *satisfied at scenario $\vec{v}$* iff $g(\vec{x},\vec{v})_j\le 0$, and
  the value $g(\vec{x},\vec{v})_j$ is the (signed) **violation**.

Feasibility is scenario-dependent: a fixed $\vec{x}$ may satisfy constraint $j$ for some
$\vec{v}\in\mathcal{V}$ and violate it for others. Hardness scores $\vec{x}$ by how the
violation is distributed over $\mathcal{V}$.

> **Encoding convention.** Constraints are always in $\le 0$ form. A natural requirement
> "produce $\ge 200$ units at uncertain yield $v_1\in[2,3]$ per acre $x_1$" is written
> $200-(v_1 x_1+y_1)\le 0$, i.e. negated coefficients $-v_1\in[-3,-2]$ and $b=-200$. This is
> the convention `LPIntervalConstraint` and the worked `farmer_problem()` follow.

## 2. The interval-LP family

All quantitative results specialize the OPUU frame to **linear programs under interval
uncertainty** (`main.tex` §3.2). The instance is

$$\bigl\{\min c^\top x:\; Ax-b\le 0,\; x\ge 0\bigr\}_{(A,b)\in\mathcal{V}},
\qquad A\in\mathbb{R}^{m\times n},\; b\in\mathbb{R}^m,$$

with the uncertainty set a **hyper-rectangle (interval box)**

$$\mathcal{V}=\Bigl(\bigtimes_{j=1}^m\bigtimes_{i=1}^n[\underline a_{ji},\overline a_{ji}]\Bigr)
\times\Bigl(\bigtimes_{j=1}^m[\underline b_j,\overline b_j]\Bigr).$$

The violation of constraint $j$ at a scenario is the affine map

$$g(\vec{x},\vec{v})_j \;=\; Z_j(\vec{x},\vec{v}) \;=\; \sum_{i=1}^n a_{ji}x_i - b_j. \tag{Z}$$

## 3. Standing assumptions

These hold throughout unless a document explicitly relaxes one.

- **(A1) Sign.** $\vec{x}\ge 0$ is fixed (the decision is given; hardness *scores* it). The
  randomness lives in the coefficients, not in $\vec{x}$ — so integrality of $\vec{x}$ does
  not change any distribution (cf. `assert_integer_solution`).

> **Remark (A1′) — feasibility of $\vec{x}$ is not assumed.** No feasibility of $\vec{x}$ —
> nominal (midpoint), weak, or strong — is assumed anywhere in `proofs/*.md`. Every property
> holds for *any* fixed $\vec{x}\ge 0$: the sign condition is the only part of (A1) ever used,
> and it is used solely to identify the box corner attaining the supremum in (β̂) below.
> In particular, nominally or weakly **infeasible** candidates are covered — they are scored,
> not excluded. This matters twice downstream: in `03-monotonicity.md`, $\mu_j>0$ *is* the
> nominally-infeasible case and the sign law covers it; and the paper's experiments (e.g. the
> microgrid plans) legitimately score infeasible solutions. Paper §4 statements should
> therefore read "for every $\vec{x}\ge 0$", not "for every feasible $\vec{x}$".
> [Referee Minor 4.]
- **(A2) Bounded intervals.** Every interval $[\underline a_{ji},\overline a_{ji}]$,
  $[\underline b_j,\overline b_j]$ is bounded with $\underline\cdot\le\overline\cdot$.
- **(A3) Uniform priors.** Conditional on the box, each $a_{ji}\sim U[\underline a_{ji},\overline a_{ji}]$
  and each $b_j\sim U[\underline b_j,\overline b_j]$. (Max-entropy choice under "interval known,
  nothing else"; `main.tex` §3.3.)
- **(A4) Independence.** The parameters $\{a_{ji}\}_{j,i}\cup\{b_j\}_j$ are mutually independent.
- **(A5) Weights.** $p_j>0$ and $\sum_{j=1}^m p_j=1$ (relative interior of $\Delta^{m-1}$;
R4-cleanup: the paper now mandates strict positivity, so the $\eta=1$ endpoint characterization
holds for *every* constraint. $p_j=0$ — dropping constraints — is an unpursued extension:
boundedness (01) survives it, the endpoint characterization (02) does not without
"positively-weighted" hedges).

Under (A3)–(A4), $Z_j$ is a sum of $K_j=n+1$ independent — generally non-identical —
uniform random variables; its law is a **generalized Irwin–Hall** distribution (lemma
`06-irwin-hall.md`).

## 4. Brittleness $\beta$

Brittleness is the **worst-case violation** of each constraint over $\mathcal{V}$:

$$\widehat\beta(\vec{x})_j \;=\; \sup_{\vec{v}\in\mathcal{V}} g(\vec{x},\vec{v})_j
\;=\; \sup_{(A,b)\in\mathcal{V}}\Bigl(\sum_{i=1}^n a_{ji}x_i-b_j\Bigr).$$

Because $g_j$ is affine in $(A,b)$ and (A1) gives $x_i\ge 0$, the supremum is attained at
the box corner that takes every $a_{ji}$ at its upper end and $b_j$ at its lower end:

$$\widehat\beta(\vec{x})_j \;=\; \sum_{i=1}^n \overline a_{ji}\,x_i - \underline b_j. \tag{β̂}$$

We use the **non-negative** brittleness that the implementation and the normalization need:

$$\boxed{\;\beta(\vec{x})_j \;=\; \max\bigl\{0,\;\widehat\beta(\vec{x})_j\bigr\}\;}\tag{β}$$

so $\beta(\vec{x})_j\ge 0$ always (matching `info["beta"] = max(beta_sup, 0.0)`). The two
agree whenever the constraint can be violated at all; they differ only in the **degenerate
case** $\widehat\beta(\vec{x})_j\le 0$, treated next.

> **Degenerate constraint ($\beta_j=0$).** $\widehat\beta(\vec{x})_j\le 0$ means
> $g(\vec{x},\vec{v})_j\le 0$ for *every* $\vec{v}\in\mathcal{V}$ — constraint $j$ is
> *strongly feasible* (satisfied across the whole box, the strong-feasibility notion of
> interval LP). It contributes no fragility, so by convention $\eta_j:=1$. Every proof must
> dispatch this case explicitly.

## 5. Hardness $\eta$

The primitive definition (`main.tex` `\eqref{hardness}`) is, with $p\in\Delta^{m-1}$,

$$\eta(\vec{x}) \;=\; \sum_{j=1}^m p_j \int_0^1
\Pr\!\bigl(\alpha\,\beta(\vec{x})_j \ge g(\vec{x},\vec{v})_j : \vec{v}\in\mathcal{V}\bigr)\,d\alpha. \tag{η}$$

Writing $F_{Z_j}(t)=\Pr(Z_j\le t)$ for the CDF of the violation, the inner probability is
$F_{Z_j}(\alpha\beta_j)$, and the change of variables $t=\alpha\beta(\vec{x})_j$ (valid when
$\beta_j>0$) gives the two equivalent **closed forms** proved downstream:

**Weighted** (per-constraint; `hardness_weighted`):

$$\eta(\vec{x}) \;=\; \sum_{j=1}^m p_j\,\eta_j(\vec{x}),\qquad
\eta_j(\vec{x})=\begin{cases}
1, & \beta(\vec{x})_j=0,\\[4pt]
\dfrac{1}{\beta(\vec{x})_j}\displaystyle\int_0^{\beta(\vec{x})_j} F_{Z_j}(t)\,dt, & \beta(\vec{x})_j>0.
\end{cases} \tag{η-w}$$

**Aggregated** (weight-free; `hardness_aggregated`), with $S=\sum_j Z_j^+$, $B=\sum_j\beta(\vec{x})_j$:

$$\eta(\vec{x}) \;=\;\begin{cases}
1, & B=0,\\[4pt]
\dfrac{1}{B}\displaystyle\int_0^{B} F_S(t)\,dt, & B>0.
\end{cases} \tag{η-a}$$

> **Primary engine (paper convention).** The **weighted** form (η-w), with the **default
> uniform weights $p_j=1/m$**, is the paper's *primary* measure: every abstract-level claim
> (boundedness, recovery, width-monotonicity under the $\mu_j\le 0$ hypothesis, scaling
> invariance, continuity) is stated for it, with its hypotheses. The **aggregated** form (η-a)
> is a clearly *labeled weight-free variant*: it shares boundedness, recovery, and
> uniform-scaling invariance, but it is **not** width-monotone (`03-monotonicity.md`), and it
> is computed in $O(m)$ via the aggregate mean-violation identity
> (`07-aggregated.md`, `09-complexity.md` C-3) — *not* via the explicit $F_S$, which is needed
> only for distributional functionals of $S$ (`09-complexity.md` C-4). [Referee Major 9.]

## 6. Formalization hooks (E3)

The two analytic operations these definitions consume are exactly the fields of the Agda
record `RealsWithIntegral` (`formal/Reals/Interface.agda`):

| Object here | Record field | Used by |
|---|---|---|
| $\sup_{\vec v\in\mathcal V} g_j$ in (β̂) | `sup`, `sup-mono` | β; monotonicity (E2-S04) |
| $\int_0^{\beta_j} F_{Z_j}$, $\int_0^B F_S$ | `∫`, `∫-mono`, `∫-nonneg`, `∫-bounded-1` | η; boundedness (E2-S02) |
| order / field laws | `_≤_`, `≤-refl`, `≤-trans`, `+-mono-≤`, `0≤1` | all |

A theorem is **fully formalized** once it is applied to a concrete instance of this record
(ADR 0002), not merely proved relative to it.

---

### Open questions for referee (E2-S10)

1. Confirm (β) — the non-negative `max{0, ·}` form — is the object we state results about,
   and that `main.tex` eq. (322) should be reconciled to it (it currently writes the signed
   $\sup$). The text already calls brittleness "non-negative".
2. Confirm the strong/weak-feasibility wording in §4 matches the Garajová et al. pipeline we
   cite for the weak/strong label (E4-S05).
