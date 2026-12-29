# Reproducibility & pinned versions

This file pins the toolchain so results and proofs reproduce from a clean checkout (backlog E0-S03;
seeded experiment registry is added when E5/E6 land). CI (`.github/workflows/ci.yml`) is the canonical
environment — these versions match it.

## Toolchain

| Component | Version | Used by |
|---|---|---|
| Python | 3.11 | math modules + `hardness_service` |
| Install | `pip install -e ".[api,dev]"` | tests need the `api` + `dev` extras |
| Solver | PuLP 3.3.2 (bundles CBC) + SciPy 1.17.1 | LP/MIP + statistics for the experiments (`experiments` extra) |
| Native solvers | cbcbox 2.937 (CBC), highspy 1.16.1 (HiGHS) | PuLP's bundled CBC is x86 and does not run on Apple Silicon without Rosetta; `experiments/solver.py` then uses cbcbox. CBC limits count CPU time, never wall-clock; HiGHS, whose limit is wall-clock, is limited by nodes. `HARDNESS_SOLVER=highs` switches to HiGHS. The committed results use native CBC; `*_highs.json` are the HiGHS counterparts. |
| Lean | 4.37.1, through elan 4.5.0 (`lean/lean-toolchain`) | `lean/`: formal counterparts of the theorems, propositions and lemmas of the paper (Appendix "Formal verification in Lean" maps them); remarks are not formalized |
| mathlib | v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (`lean/lake-manifest.json`) | `lean/` |
| Agda | 2.6.4.3 (CI gate) | `formal/` typecheck (earlier development; the paper does not rely on it) |
| agda-stdlib | recommended for Agda 2.6.4.3 (= v2.0) | `formal/` (`depend: standard-library`) |
| LaTeX | TeX Live (lualatex) | `docs/Study_of_hardness/main.tex` |

> **CI is the audit gate** and pins Agda 2.6.4.3 (via `wenkokke/setup-agda`, which tops out at
> 2.7.0.1). Local development has additionally been verified on **Agda 2.8.0 + stdlib v2.4**
> (`brew install agda`; stdlib registered in `~/.agda/libraries`). The `formal/` code is deliberately
> kept within the **common stdlib API subset** so both toolchains accept it — the rational lemmas it
> uses (`≤-refl`, `≤-trans`, `+-mono-≤`, `nonNegative⁻¹`) have identical signatures in stdlib 2.0, 2.1.1
> and 2.4. The Agda/stdlib pins may be bumped when the analytic reals provider is chosen (see
> `docs/adr/0002-agda-reals-foundation.md`); update this table and the CI workflow together.

## Reproduce locally

```sh
# 0. Repro-check — re-derive one deterministic result and diff vs committed goldens
make repro-check                           # or: python experiments/repro_check.py

# 1. Proofs (needs Docker; not part of CI yet)
lean/instalar.sh                           # once: toolchain and mathlib, inside a container
lean/verificar.sh                          # everything, from scratch, no network; ends with APROVADO
cd formal && agda Everything.agda          # earlier Agda development; exits 0, prints nothing

# 2. Tests
pip install -e ".[api,dev]"
HARDNESS_EXECUTOR=inline pytest -q

# 3. Paper
cd docs/Study_of_hardness && latexmk -lualatex main.tex
```

`make ci` runs all four (repro-check, test, agda, paper); `make install-experiments` adds the
experiment toolchain (`pip install -e ".[experiments]"` — PuLP/CBC + SciPy).

### Candidate pools

`experiments/data/pools/<solver>/*.jsonl.gz` holds the candidate solutions the committed results were
computed from. Generating them is the only step that needs a solver, and it is not exactly
reproducible: a time-limited CVRP solve can return a different route on a slower machine. With the
pools in place, `h1`–`h4`, `tolerance_sensitivity.py` and `case_cvrp.py` are deterministic
(`block_b.py` and `block_d.py` still solve as they run). Delete a pool file to regenerate it. The CVRP study also needs the sibling project SIROM
(`SIROM_BACKEND`, commit `d2300d7`) to rebuild the interval LPs.

## Seed registry

Each experiment registers its master seed(s) here so every figure and table is regenerable. One row
per committed artifact; derived per-instance offsets are documented so a single row fully determines
the run. `tests/test_process.py` audits that every `experiments/*.py` script defining a master-seed
constant appears in this file.

| Artifact | Master seed(s) | Notes |
|---|---|---|
| Instance grid (`experiments/generate.py`) | `20260605` | `generate_grid()` default; `experiments/data/manifest.json` is the committed hash lock. `python experiments/generate.py --check` re-derives and verifies. |
| H1 (`experiments/h1_divergence.py` → `results/h1_divergence.json`, `h1_tau_distribution.png`) | `20260605` | Candidate-solution seed per instance = `master_seed + idx`. Ground-truth seeds: `7` (3 000-scenario validity subset), `11` (20 000-scenario reversal confirmation). Sensitivity sweep master seeds: `20260605, 444, 555, 111, 222, 333` over the (n, m) cells. |
| H2 (`experiments/h2_correlation.py` → `results/h2_correlation.json`) | `20260605` | Candidate seed per instance = `master_seed + idx`; realized-robustness evaluation `EVAL_SEED = 20260607` (6 000 scenarios, disjoint from the closed-form computation). |
| H3 (`experiments/h3_oos.py` → `results/h3_oos.json`) | `20260605` | Candidate seed per instance = `master_seed + idx`; train/test split seed per instance = `master_seed + 1000 + idx` (8 000 scenarios, 50/50 disjoint). |
| Microgrid illustration (`experiments/case_microgrid.py` → `results/case_microgrid.json`) | `20260607`, `99991` | `XCHECK_SEED = 20260607` (200 000 scenarios, closed-form vs sampling cross-check); `EVAL_SEED = 99991` (200 000 scenarios, independent realized-robustness ground truth). |
| Microgrid at 48 sites (`experiments/case_microgrid_sites.py` → `results/case_microgrid_sites.json`) | `0`, `20261228`, `20261229` | Data: `data/microgrid_cf.npz`, derived from NASA POWER by `microgrid_data.py` (only that step needs the network). Bootstrap `BOOT_SEED = 0`; `RANDOM_SEED = 20261228` (1000 random instances); `NEIGHBOUR_SEED = 20261229` (1000 neighbours of the illustrative instance). |
| Tolerance sensitivity (`experiments/tolerance_sensitivity.py` → `results/tolerance_sensitivity.json`) | — | No new draws: rescores the cached pools at nine tolerances. |
| Γ scorer, three rules (`experiments/gamma_rules.py` → `results/gamma_rules.json`; with `HARDNESS_SOLVER=highs`, `gamma_rules_highs.json`) | as H4 | Same pools, scenarios and seeds as H4; no solver. The registered rule, A, and the rule in force (B) of the 2026-12-28 amendment. |
| Radius and rows without uncertainty (`experiments/check_radius_rows.py` → `results/check_radius_rows.json`) | — | Counts, over the stored pools and the microgrid plans, how many radii the 2026-12-28 correction changes (none). On the routes it changes only part of them: a route with a tight row that does carry uncertainty keeps radius 0. That rescoring is `case_cvrp.py`. |
| Mean score as an objective (`experiments/check_mean_objective.py` → `results/check_mean_objective.json`) | `7` | `SEED = 7` picks up to 5 candidate pairs per cached H1 pool; no solver. |
| Microgrid dual prices (`experiments/check_microgrid_prices.py` → `results/check_microgrid_prices.json`) | — | Seed-free: re-solves the illustrative instance by elimination and differentiates it numerically. |
| CVRP case study (`experiments/case_cvrp.py` → `results/case_cvrp.json`, `case_cvrp_suite.json`; with `HARDNESS_SOLVER=highs`, `case_cvrp_highs.json`) | `20260608`, `4242` | `HARD_SEED = 20260608` (4 000 scenarios, η sampling estimator); `GT_SEED = 4242` (8 000 scenarios, independent ground truth); candidate-route seed per instance = `1000 + idx`. To rescore the stored routes without a solver or the network: `HARDNESS_POOLS_ONLY=1`, `VRP_CACHE_DIR` with the seven VRP-REP zip files, `SIROM_BACKEND` with SIROM at commit `d2300d7` (and `SIROM_COMMIT=d2300d7` if it is an extracted archive); then `case_cvrp.py` and `case_cvrp.py --suite`. |
| Proof numeric checks (`docs/Study_of_hardness/proofs/check_proofs.py`, gated by `tests/test_proofs.py`) | `20260605` | One `default_rng(20260605)` drives all randomized closed-form checks; the test gate uses the same seed. |
| Repro check (`experiments/repro_check.py`) | — | Seed-free: one deterministic closed-form value (farmer instance), tight floating-point tolerance. |
| Numbers quoted in the prose (`tests/test_prose_numbers.py`) | `0`–`465` | Covers the sentences listed in that file, not every number in the article: each must be in the paper. What backs it differs. Recomputed from the stored candidate pools: the H1 decisions, the mixed-pool decisions at 0.95, the reversal rates, and the agreement of Γ between solvers. Recomputed from stored summaries: the mixed-pool decisions at the other thresholds and the CVRP decisions with the tolerance in force. Read as stored: the other numbers, including the CVRP decision without a tolerance (rebuilding those instances needs SIROM and the VRP-REP files). Checked against a formula, not a result: the truncated-normal deviations and the width law. One check draws its own seeded scenarios (how often binary candidates fail). `python -m pytest tests/test_prose_numbers.py -q` |

### New in R1

The revision-R1 scripts register their master seeds here as each script lands; a row is appended
per committed artifact, same format as above. No R1 row may be missing
once its script defines a seed (enforced by the `tests/test_process.py` seed audit).

| Artifact | Master seed(s) | Notes |
|---|---|---|
| H4 head-to-head (`experiments/h4_head_to_head.py` → `results/h4_head_to_head.json`) | `20260605`, `20260610` | Grid + candidate pools from `master_seed = 20260605` (feasible-pool seed = `master_seed + idx`; infeasible stratum derives `+ 777`); misspecified-ground-truth base `GT_SEED_BASE = 20260610`, per-instance per-distribution seed = `dist_seed(GT_SEED_BASE + idx, dist)`; bootstrap seed `0`. |
| Block B regeneration (`experiments/block_b.py` → `figures_blockB` data) | `20260611` | `BLOCK_B_SEED = 20260611` drives the width-sweep grid (same root seed across width cells, so width is the only varying factor) and the candidate pools per cell. |
| Block D exploratory runtime (`experiments/block_d.py` → `results/block_d.json`) | `20260612` | `BLOCK_D_SEED = 20260612` drives the size/width/density design and per-instance seeds; CBC runtimes are median-of-3 wall-clock repeats (timing itself is hardware-dependent; the instances and η values are exactly reproducible). |
| H3 misspecified test oracles (`experiments/h3_oos.py`, R1 extension) | `20260605` (+`5000+idx` per dist) | Train/test split seed unchanged (`master_seed + 1000 + idx`); each misspecified TEST draw uses `dist_seed(master_seed + 5000 + idx, dist)`. |

### New in R4 (amendment 2026-06-11)

The chance baseline (`baselines/chance.py`) is now **exact** on its main path (closed-form
`F_S` quantile via `OPUUHardness.aggregate_cdf`; per-constraint exact quantiles + Bonferroni
aggregation beyond 12 active constraints) and **consumes no sampling seed**. The Monte-Carlo
version is preserved as the registered cross-check `chance_sampled` (4 000 scenarios,
`DEFAULT_SEED = 20260607` in `baselines/_sampling.py`; used only by tests). H4 adds the
normalized-magnitude oracle `E_Q[S]/B_x` (no new seed: it reuses each instance's shared
scenario set). H1/H3/H4 chance rows regenerate under the same master seeds above.

| Artifact | Master seed(s) | Notes |
|---|---|---|
| CVRP full-instance tier, heuristic pool (`experiments/case_cvrp.py --full-heuristic` → full-tier entry of `results/case_cvrp_suite.json`) | `20260613` | `FULL_POOL_SEED = 20260613` drives the no-MILP route pool on the full A-n32-k05 (Clarke–Wright savings noise, relocate/swap moves and pool-member picks, across the protection-level spectrum `FULL_PROTECTION_LEVELS`); scoring reuses `HARD_SEED`/`GT_SEED` above via the structure-aware sparse sampler (same box/independence; only interval-width cells are drawn). The flag updates ONLY the suite JSON's full-tier entry, in place. |
| Optimization-over-hardness harness (`experiments/eta_opt.py` → `results/eta_opt.json`, `tables/tab_eta_opt.tex`) | `20260611` | `SEED = 20260611`; each Monte-Carlo diagnostic block uses its own `default_rng(SEED + block)` (T1→+1, T2→+2, T5→+5, T6→+6), so block order does not affect draws. The headline numbers (price-of-hardness curve `c*(τ)`, Soyster cost, maximin `τ*`) are RNG-free (exact dual simplex in fractions, cross-checked by SLSQP from fixed starts; Soyster cost by HiGHS). Artifact values rounded to 6 dp (cross-arch); gated by `tests/test_eta_opt.py` + `make_tables.py --check`. |

The generated `experiments/data/instances.json` is git-ignored (regenerable from the master seed via
`python experiments/generate.py`); the manifest of per-instance hashes is committed.

> **Service caps (R1).** The closed-form engine cap is now `HARDNESS_CLOSED_FORM_MAX_TERMS`
> (per-constraint *uncertain terms* K, default 20 — the cost driver is the per-constraint power set,
> not the variable count; the old `HARDNESS_CLOSED_FORM_MAX_VARS` name is retired). The aggregated
> mode is linear in m via the mean-violation identity; the exponential cross-validation mode
> `aggregated_fs` is additionally capped at 12 active constraints.
