# R7 Plan — Final Polish: Formalize, Rebalance, Audit (Epic E14)

**For:** Claude Code, after E13/R6 execution. **Referee verdict (R7, main(4).pdf, 67 pp):** *major
revision, positive* — second consecutive round with zero mathematical findings. Their closing list is
seven execution items; this plan maps them 1:1. Same rules as R5/R6: register Epic E14 in
`BACKLOG.md`; re-anchor by grep; gates at every phase boundary; **add no new theory** (the only new
mathematical object is the extracted gluing lemma, which is a refactor of the existing proof — it
still gets a fresh derivation entry in `proofs/10-optimization.md`).

**Audited state (2026-06-12):** 67 pp. Confirmed live targets: §2.6 "the contribution of the present
paper is narrow" (~main.tex:359); no reporting-vs-design paragraph (only the §opt "design vehicles"
sentence); abstract "the theory extends distributionally robustly" (abstract ~line 14, the
band-limitation sentence already follows it); no computational-model paragraph (grep "no Monte Carlo
and no numerical integration" → 0 hits); "not a one-piece sublevel argument" at main.tex:134 (intro —
reviewer tolerates it there; audit the body); no extracted gluing lemma; last build log has 0
undefined refs (re-verify on a fresh build).

---

## P1 — Rewrite §2.6 to the three-result hierarchy (reviewer 4.2)
Anchor: grep `contribution of the present paper is narrow` (~359). Replace the three-claim
(calibration / exact evaluation / property suite) framing with the same hierarchy the introduction
now uses: (1) representation/calibration — what hardness is (self-normalized ICC, `thm:axioms`,
`lem:mvi`); (2) convex superlevel sets — why hardness optimizes (`thm:opt-quasiconcave`, the gluing);
(3) the robust counterpart RC(τ) and its likelihood-ratio-band DR extension — what optimization model
it yields. Exact evaluation, the property suite, monotonicity, maximin, Charnes–Cooper, and the
empirical study are introduced as supporting material in one closing sentence. Delete the word
"narrow." AC: §2.6 and the intro state the SAME three results in the same order; latexmk green.

## P2 — Reporting vs. design paragraph (reviewer 4.3)
Insert the reviewer's distinction twice — introduction (where the weighted form is declared) and the
opening of §opt-hardness:

> We distinguish reporting from design. The weighted scalar η(x) = Σ_j p_j η_j(x) summarizes a
> solution for comparison and reporting; it is the number the computational study tabulates.
> Optimization is built from the vector (η_j)_j — through componentwise thresholds η_j(x) ≥ τ_j or
> maximin hardness — because weighted sums of ratios are not quasi-concave in general
> (\S\ref{sec:bg-convex-risk}); the design formulations need no weights.

Reconcile Definition 2's sentence "this weighted form … is the hardness measure of this paper": amend
to "…is the paper's *reporting* measure; the design formulations of \S\ref{sec:opt-hardness} use the
per-constraint vector." Check the abstract for consistency (it should mention the vector-based
counterpart, not imply RC(τ) constrains the scalar). AC: paragraph at both sites; no remaining
sentence implies the scalar is what RC(τ) optimizes.

## P3 — Make Theorem 3 unmissable: extracted lemma + schematic figure (reviewer 4.4)
(a) Insert before the theorem, and re-derive in `proofs/10-optimization.md`:

```latex
\begin{lemma}[Convex gluing along a hyperplane]
\label{lem:opt-gluing}
Let $D\subseteq\mathbb{R}^n$ be convex, $h:D\to\mathbb{R}$ affine, and $\psi:D\to\mathbb{R}$
convex, with $\psi(x)\le0$ for every $x\in D$ with $h(x)=0$. Then
$\{x\in D: h(x)\le0\}\,\cup\,\{x\in D:\psi(x)\le0\}$ is convex.
\end{lemma}
\begin{proof}
Take $x_1,x_2$ in the union; if both lie in the same member, the segment stays there (a halfspace
intersected with $D$, resp.\ a convex sublevel set). Otherwise, say $h(x_1)\le0<h(x_2)$, so
$\psi(x_2)\le0$. Since $h$ is affine, the segment crosses $\{h=0\}$ at a unique $x_0$, where
$\psi(x_0)\le0$ by hypothesis. On $[x_1,x_0]$, $h\le0$; on $[x_0,x_2]$, $\psi\le0$ by convexity
from $\psi(x_0)\le0$ and $\psi(x_2)\le0$.
\end{proof}
```

(b) Restate the proof of `thm:opt-quasiconcave` to *invoke* the lemma: $D=\mathbb{R}^n_+$,
$h=\hat g_j$, $\psi=\psi_\tau=\phi_j-(1-\tau)\hat g_j$; the hypothesis "$\psi_\tau\le0$ on
$\{\hat g_j=0\}$" is exactly Lemma `lem:opt-cvx`(iv) ($\phi_j=0$ there, so $\psi_\tau=0$). Keep the
exposed-branch equivalence and closedness as before; the six-step structure shrinks to: objects,
convex/affine, branch split, exposed-branch equivalence, "apply Lemma~\ref{lem:opt-gluing}",
endpoint/closedness. (c) Add a TikZ schematic (no data; place beside the theorem):

```latex
\begin{figure}[t]\centering
\begin{tikzpicture}[scale=0.85]
  \fill[blue!12] (0,0) -- (2.2,0) -- (2.2,3.2) -- (0,3.2) -- cycle;            % protected
  \fill[orange!15] (2.2,0) .. controls (3.0,1.0) and (3.4,2.4) .. (2.2,3.2)    % exposed sublevel
                   -- cycle;
  \draw[thick] (2.2,-0.2) -- (2.2,3.4) node[above] {$\hat g_j=0$};
  \draw[thick,orange!60!black] (2.2,0) .. controls (3.0,1.0) and (3.4,2.4) .. (2.2,3.2)
       node[midway,right] {$\psi_\tau=0$};
  \node at (1.0,1.6) {\small $\hat g_j\le0$ ($\eta_j=1$)};
  \node at (2.75,1.6) {\small $\psi_\tau\le0$};
  \draw[very thick,red!70!black] (0.6,0.6) -- node[pos=0.46,below] {\small $x_0$} (3.05,2.1);
  \fill (0.6,0.6) circle (1.4pt) node[below left] {\small $x_1$};
  \fill (3.05,2.1) circle (1.4pt) node[right] {\small $x_2$};
  \fill (2.2,1.95) circle (1.4pt);
\end{tikzpicture}
\caption{The two branches of $S_j(\tau)$ and a mixed segment: the protected halfspace
$\{\hat g_j\le0\}$ and the convex exposed branch $\{\psi_\tau\le0\}$ meet along
$\{\hat g_j=0\}$, where $\phi_j=\beta_j=0$ forces $\psi_\tau=0$
(Lemma~\ref{lem:opt-gluing}). Schematic; the curved boundary is piecewise polynomial.}
\label{fig:opt-gluing}
\end{figure}
```

Adjust coordinates so the picture compiles cleanly and the red segment visibly crosses the line at
the marked dot. AC: lemma + invocation + figure in; T2 (superlevel) and the gluing assertion in
`experiments/eta_opt.py` unchanged and green; derivation entry appended.

## P4 — Computational-model paragraph (reviewer 4.5)
Place immediately after RC(τ)'s "exact-oracle convex program" statement (and cross-reference it from
the complexity discussion in §closed-form):

> \emph{What ``exact'' means.} Exactness here is deterministic evaluation of finite closed-form
> expressions: no Monte Carlo and no numerical integration enter the value or separation oracles.
> It does not mean polynomial-time bit-complexity --- per-constraint evaluation is
> $\Theta(2^{K_j})$ and \#P-hard in $K_j$ (Proposition~\ref{prop:cost-perconstraint},
> Remark~\ref{rem:sharpP}) --- nor a rational closed form: the DR separation additionally performs
> one deterministic quantile solve on a piecewise-polynomial CDF (a root of a univariate polynomial
> on a bracketed piece). The outer cutting-plane scheme has the standard oracle-complexity
> guarantees, which we do not analyze here.

(Reconcile remark label by grep — the #P remark's actual label may differ.) AC: paragraph in; no
other site claims more than this; the #P sentence and this paragraph cite each other.

## P5 — Abstract DRO wording (reviewer 4.6)
Anchor: abstract, `the theory extends distributionally robustly`. Replace with "the theory extends to
a likelihood-ratio-band distributionally robust variant" (keep the following limitation sentence
exactly as is). AC: phrase replaced; abstract still ≤ 180 words.

## P6 — Empirical compression, 25–35% (reviewer 4.7)
Audit what E13 already moved, then cut the *main-text* study to: divergence/non-redundancy + the
target-functional table pair + microgrid (with RC epilogue) + one compact CVRP subsection. Farmer in
main text ≤ 1 page (pointer to appendix). Top-pick: confirm appendix-only with one in-text sentence.
Reproducibility narrative: one paragraph, pointer to appendix. Measure before/after page counts of
the study section and record them in the close-out. AC: study section reduced ≥ 25% in pages;
`make_tables --check` green (only \input sites move, never table files); no quoted number changes.

## P7 — Hierarchy pass and length (reviewer 4.1, 4.8, 5.4)
Theorem 2 (representation): keep, but strip any "equal billing" rhetoric — one intro sentence, no
abstract real estate beyond the existing clause; explicitly introduced as supporting
("legitimizes the functional form; the optimization theory does not depend on it"). Agda: confirm
one line in §repro only. Aggregate CDF theorem: statement compressed to a pointer if still long in
main text. Global target: ≤ 60 pages this round (67 → cut; the study compression of P6 plus these
demotions should achieve it; record the actual). AC: three-result hierarchy visible in abstract,
intro, §2.6, and conclusion — all four consistent; page count recorded.

## P8 — Body-tone audit (reviewer 5.1)
The intro instance of "not a one-piece sublevel argument" (~134) may stay (reviewer tolerates it in
the introduction). Grep the body and §opt for rhetorical flourishes
(`not a one-piece|earns its|named and managed|we say so|impossible to misread`) and formalize any
hits outside the introduction. AC: body formal; grep list clean outside intro.

## P9 — Cross-reference audit (reviewer 5.2)
Fresh `latexmk -lualatex main.tex`; fail the story on any "undefined reference/citation" in the log;
additionally grep prose for hardcoded section/appendix mentions (`§7\.|Appendix [A-H]` as literal
text not produced by \ref) and convert to \ref/\autoref. AC: zero undefined refs on a clean build;
no hardcoded stale numbers.

## P10 — Aggregate vs. weighted visibility in CVRP (reviewer 5.3)
One sentence at the CVRP subsection opening: "Routes are scored by the *aggregated* engine (the
O(m) path of Corollary~\ref{cor:agg-linear}); recall it is a different object from the weighted
reporting score and does not inherit width monotonicity (Remark~…)." Reconcile the remark label by
grep. AC: sentence in; engine-comparison table cross-referenced.

## P11 — Gates and close-out
Extend the grep gate: forbid `contribution of the present paper is narrow` and
`extends distributionally robustly` (the unqualified form); require `likelihood-ratio-band` in the
abstract. Full close-out as `R7_CLOSEOUT.md` ticking reviewer items 4.1–4.8 and 5.1–5.4 with
resolving commits; three CI gates + pytest + `make_tables --check`; fresh-checkout build; BACKLOG
E14 + Obsidian reconcile.

---

## Do-NOT list
- No new theorems beyond Lemma `lem:opt-gluing` (a refactor of the existing proof — re-derive it
  anyway; its hypothesis must cite `lem:opt-cvx`(iv), nothing else).
- No experiment re-runs; no quoted-number changes (if an edit would change one, the edit is wrong).
- Do not weaken: the DR limitation sentence, the oracle-family honesty, the degeneracy reporting,
  the "exact ≠ polynomial-time" distinction (P4 strengthens it).
- Do not remove Theorem 2 or the property suite — demote rhetorically, keep mathematically.

## Context for the implementer
R7 is the second consecutive round with zero mathematical findings; the verdict moved to "major
revision, positive" and the reviewer states the paper now has "a plausible path to a top journal."
Their summary of the right story — "a normalized expected-violation score; its superlevel sets are
convex; therefore a new robust counterpart family" — is the structure every edit should serve. This
round is the last planned subtraction round: if executed faithfully, the next submission decision is
Renan's, not a plan's.
