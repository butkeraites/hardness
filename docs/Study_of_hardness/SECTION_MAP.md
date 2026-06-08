# Section map: Block A–E → §1–8 restructure (E1-S01)

Maps the old block structure of `main.tex` onto the EJOR/C&OR §1–8 arc of `PAPER_PLAN.md` §3.
Derived from a parallel inventory of every region of the manuscript (one reader per region) plus the
plan. The **content checklist** at the bottom is the audit guarantee: every listed label / float /
result must still exist (and resolve) after the restructure.

## Target structure

| § | Title | Built from |
|---|---|---|
| 1 | Introduction | current Introduction motivation (L60–71) + a **new numbered contributions list** + roadmap |
| 2 | Background and related work | the survey moved out of §1: foundations, weak/strong feasibility, the four robustness measures, complexity survey, and the NVDIC/bw/RRF/price-of-robustness positioning paragraph |
| 3 | The hardness measure | "Preliminaries and Framework" (OPUU, brittleness, hardness, interval-LP) |
| 4 | Closed-form computation and complexity | "Analytical Formulation of Hardness" (worst-case β, violation distribution, Irwin–Hall CDF, aggregated CDF `thm:FS`, complexity) |
| 5 | Analytical properties | Block C **theory half**: `lem:mvi` + Propositions `prop:bounded/recovery/monotone/affine/continuity` + remarks — moved to precede the computational study |
| 6 | Computational study | the experiments, **led by the H1 divergence result** (`sec:divergence`), then Γ-orthogonality, then Blocks B/A/D, then the farmer case study |
| 7 | Discussion and limitations | Block E "theoretical implications" + the demoted runtime-proxy thesis |
| 8 | Conclusion and future work | condensed Block E |
| App. A | Full proofs (`app:proofs`) | unchanged |
| App. B | Reproducibility (`app:repro`) | unchanged |

## §4 / §5 ordering — decision

`PAPER_PLAN.md` §3 lists §4 = properties, §5 = computation. We instead use **§4 = closed-form
computation, §5 = analytical properties** (computation first). Rationale: the property proofs (e.g.
continuity) reference `thm:FS`, which lives in the closed-form section — computation-first keeps that a
backward reference, matches the existing content order (closed form already follows the definitions),
and minimizes block moves. Both orderings satisfy the hard constraint that **properties precede the
computational study (§6)**. Flagged for author reconciliation; if the plan's order is preferred, swap
§4↔§5 (the continuity proof's `\ref{thm:FS}` then becomes a resolvable forward reference).

## Label preservation (critical — these have inbound `\ref`s)

Keep verbatim even as titles drop "Block": `sec:closedform`, `sec:blockC`, `sec:divergence`,
`sec:blockE`, `thm:FS`, all `eq:*`/`fig:*`/`tab:*`/`alg:*`/`prop:*`/`lem:*`. `sec:hardness-01lp` is
re-used as the §6 label (no other inbound refs found).

## Scope: executed now vs deferred

**Executed now — the structural §1–8 arc (content-preserving, build-green):**
re-level Preliminaries→§3 and Analytical Formulation→§4; split §1 into §1 + §2; carve Block C theory
into a standalone §5 before the experiments; rename the experiments section to §6 and re-level
Blocks A/B/D + divergence + Γ-comparison to subsections (titles drop "Block", labels kept); split
Block E into §7 + §8; add a concise numbered contributions list to §1.

**Done (notation + definition dedup pass, commit after the restructure):**
- **Notation unified** — `H(x)`→`η(x)` (47×), `H_i`→`η_i`, bare `$H$`→`$\eta$` across the former
  Blocks (the monotonicity-proof `H_j = sup D` is a different quantity and was preserved); `1/m`
  reconciled to the weighted `Σ_j p_j η_j` form everywhere (uniform `p_j=1/m` as the stated default).
- **Definitions de-duplicated** — the η/β/interval-LP restatements in §5 ("Analytical formulation")
  and §6 (Block B "Conceptual Definition") replaced with `\eqref{hardness_lp}` pointers to the single
  canonical definition in §3; the two brittleness-interpretation paragraphs in §4 merged.

**Done (lead-with-H1 + §6 cut/tense pass):**
- §6 now **leads with the H1 divergence result** (Overview → non-redundancy → reproduction →
  estimation → comparative → computational behavior); the stale future-tense "Experimental Design"
  preview of Blocks A–F was replaced by a present-tense overview.
- **All "Block A–E/F" prose references removed** (renamed subsection titles, descriptive prose, or
  `\S\ref` pointers), future tense converted to present, and the auto-generated provenance / banner
  comments stripped.

**Done (§1/abstract rewrite + farmer relocation, E1-S02):**
- **Abstract rewritten** — de-blocked, ~200-word gap→measure→properties→evidence→reproduction arc
  (binary feasibility / worst-case over-conservatism gap → η + Irwin–Hall closed form → five proven
  properties, machine-checked → pre-registered non-redundancy vs all six baselines, NVDIC sharpest,
  tracks realized out-of-sample robustness → release). No block jargon.
- **§1 opening sharpened** — leads with the gap (weak/strong dichotomy is coarse; worst-case collapses
  the violation distribution to one adverse scenario) before the hardness claim; all four motivating
  citations (Roy2010, Kouvelis1997, Hladik2012, Garajova2025) retained; contributions list + roadmap
  unchanged.
- **Farmer case study relocated** — moved from the old §4 `\subsection{Discussion}` to close §6 as
  `\subsection{A worked case study: the farmer's problem}` (`\label{sec:farmer}`), after "Computational
  behavior and runtime correlation" and before §7. `fig:f_z3` (+ its `\ref`) moved intact; redundant
  opening sentence trimmed; new lead-in added. The §4 subsection was renamed to "Summary of the
  closed-form computation" (the 3-point analytical summary stays in §4), and the stale "In the next
  section … 0–1 interval linear programming" transition plus the stale runtime→divergence forward
  pointer were removed. Build: 53 pages, 0 undefined refs, floats unchanged (11 fig / 3 tab / 3 alg).

**Still deferred to follow-on E1 stories (recorded so nothing is lost):**
- **Finer §4 dedup** — the support-of-$Z_j$ fact (stated ~4×), the "normalized average of CDF values"
  paragraph (2×), and the reproduction-methodology / instance-generation / output-list duplicates.
- **`alg:blockB`→§4, baseline definitions→§2** (done if low-risk; otherwise deferred).
- **Cut pass** — comment banners, block-narrative sentences, padding "intuition" paragraphs, the
  measure-theory tutorial; tense fix (future→present); the `fig:blockC-hardness-vs-gamma`
  caption/body contradiction.
- Verify `figures_blockD/*.pdf` assets and the 40 % aggregated-non-monotonicity statistic have repro
  backing before they headline §6.

## Content checklist (must survive + resolve after the restructure)

Equations: `opt1`, `hardness`, `opt2`, `hardness_lp`, `cdf_irwinhall`, `eq:hpos`, `eq:FS-closed`
(+ add `eq:eta-weighted-closed`). Theorem `thm:FS` + proof. Lemma `lem:mvi`; Propositions
`prop:bounded/recovery/monotone/affine/continuity` (+ proofs in App. A). Figures `fig:cdf_geom`,
`fig:pdf_triangle`, `fig:pdf_trapezoid`, `fig:f_z3`, `fig:blockA-gap-vs-delta`,
`fig:blockA-std-boxplot`, `fig:blockB-hardness-delta`, `fig:blockB-scatter`,
`fig:blockC-hardness-vs-gamma`, `fig:blockD-runtime`, `fig:blockD-correlation`,
`fig:f_z3` (farmer), `fig:microgrid-cdf` (microgrid case study),
`fig:cvrp-tau` (scaled CVRP validation). Tables
`tab:blockA-summary`, `tab:blockB-summary`, `tab:h1`, `tab:microgrid`. Algorithms `alg:blockA`, `alg:blockB`,
`alg:blockD`. Section labels `sec:closedform`, `sec:blockC`, `sec:divergence`, `sec:blockE`,
`sec:blockA/results-blockA/blockB/results-blockB/blockC-comparison/blockD/blockD-pipeline/blockD-results`.
Appendices `app:proofs`, `app:repro` + the `\defi{OPUU}` environment. Numeric results: `tab:h1`
(NVDIC 0.49 … brittleness 0.84), realized-robustness τ_b 0.91, farmer η₃≈0.76. Forward ref
`\ref{sec:divergence}` (§1) and `\ref{thm:FS}` (continuity proof) remain resolvable. All citations
retained.
