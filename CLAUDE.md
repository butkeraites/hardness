# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A research codebase for **hardness** — a graded, normalized ([0,1]) robustness measure for linear programs under *interval* uncertainty. It is continuous in the plan and the data except where a row has no uncertainty at the plan and is exactly tight (`prop:continuity`). It accompanies the paper in `docs/Study_of_hardness/main.tex` (sole author: Renan Butkeraites). The aggregated form, brittleness and the endpoint `η = 1` come from the doctoral thesis (Butkeraites 2021, §4.2), cited in the paper; never present them as new here. Hardness `η(x)` aggregates per-constraint *brittleness* `β_j(x)` (worst-case constraint violation over the uncertainty set) into a single scalar that ranks feasible solutions by how resistant they are to uncertainty.

Core definition (paper Eq. `hardness`): `η(x) = Σ_j p_j ∫₀¹ Pr(α·β_j(x) ≥ g_j(x,v) : v∈V) dα`, where `g_j` is the violation of constraint `j` under scenario `v`, `β_j` is the worst-case violation, and `p_j` are constraint weights.

## Setup & commands

- Python 3.11 (`.python-version`; `pyproject.toml` requires `>=3.11`). Core math dep is `numpy`; `requirements.txt` also pins `matplotlib` (used only by the plotting demos, e.g. `plantation_vs_aquisition`). The HTTP service deps (`fastapi`, `uvicorn`, `pydantic`, `redis`) are the `api` extra in `pyproject.toml` / `requirements-api.txt`.
- Install math only: `pip install -r requirements.txt`. Install service + tests: `pip install -e ".[api,dev]"`.
- Run a module's built-in demo: `python hardness_fechado.py` or `python hardness_com_sampling.py` — each file's `if __name__ == "__main__"` block is a smoke test.
- Tests live in `tests/` (pytest + FastAPI `TestClient`); run `pytest -q`. `test_api.py` covers the service; `test_proofs.py` is the **E2-proof gate** — it runs `docs/Study_of_hardness/proofs/check_proofs.py`, asserting the closed forms the proofs claim (Irwin–Hall CDF, boundedness, the mean-violation identity, width-monotonicity sign) actually match `hardness_fechado.py`. The math modules still have no *direct* unit tests beyond this (the demos serve that role).
- Agda proofs live in `formal/`; typecheck with `cd formal && agda Everything.agda` (needs Agda 2.6.4.3 + agda-stdlib registered as `standard-library`).
- **Run the three CI gates locally before pushing** (they mirror `.github/workflows/ci.yml` exactly — see `REPRODUCE.md` for pinned versions):

  ```sh
  cd formal && agda Everything.agda                       # gate 1: Agda --safe typecheck
  HARDNESS_EXECUTOR=inline pytest -q                       # gate 2: tests
  (cd docs/Study_of_hardness && latexmk -lualatex main.tex)  # gate 3: paper build
  ```

  Prefer fixing a red gate locally over discovering it in CI. The `agda` job is `--safe`, so **`postulate` is forbidden** — model assumptions as record fields / module parameters, not axioms (see `formal/`).

## The two implementations (key architecture)

There are **two independent ways to compute the same hardness measure** — keep them conceptually aligned but note they share no code:

1. **`hardness_com_sampling.py` — empirical / Monte-Carlo.** Takes a precomputed matrix of constraint violations `g_j(x, v_k)` (shape `(N_scenarios, m_constraints)`) and estimates hardness numerically: `β_j = max_k g_j⁺`, then integrates the empirical CDF `Π̂(α)` over `α∈[0,1]` via `np.trapezoid`. This is the **aggregated** view (`S = Σ_j Z_j⁺`). Includes `bootstrap_hardness` (resampling CIs) and `compute_hardness_batch` (compare many solutions). Convention: `g ≤ 0` = no violation, `g > 0` = violation. Convergence: `η = 1` means full protection, `η → 0` means fragile.

2. **`hardness_fechado.py` — closed-form / analytical.** Computes the *exact* hardness for the interval-LP family without sampling. The chain is:
   - `LPIntervalConstraint(a_lo, a_hi, b_lo, b_hi)` describes one constraint `a·x ≤ b` with interval coefficients. `build_distribution(x)` turns it into the distribution of the violation `Z_j = a·x − b` for a *given* solution `x`, modeled as a sum of independent uniforms (offset constants are folded out of the random terms).
   - `GeneralizedUniformSum(l, r)` is that sum-of-uniforms distribution. It precomputes the inclusion–exclusion `τ_J` shifts and signs over the power set of components, giving a closed-form CDF `F(t)` and `∫₀ᵀ F` (`integral_F_0_T`). **Cost is exponential in K** (number of random terms per constraint) and, for `hardness_aggregated`, in `m` (number of constraints) — power sets over both.
   - `OPUUHardness(constraints, weights)` is the top-level calculator. `hardness(x, mode=...)` dispatches to:
     - `mode="weighted"`: `η = Σ_j p_j · (∫₀^{β_j} F_j)/β_j` — per-constraint, requires weights.
     - `mode="aggregated"`: exact CDF of the aggregate `S = Σ_j Z_j⁺` via nested inclusion–exclusion over subsets of constraints × power sets of each constraint's components; integrates `∫₀^B F_S` with `B = Σ_j β_j`. Weight-free.

### Encoding constraints (important convention)

Constraints are encoded in `≤ 0` form. A natural constraint like "need ≥ 200 units, where yield `v₁ ∈ [2,3]` per acre `x₁`" → `200 − (v₁·x₁ + y₁) ≤ 0` becomes coefficient intervals on the *negated* terms: `-v₁ ∈ [-3,-2]`, with `b = -200`. The `farmer_problem()` and `plantation_vs_aquisition()` functions in `hardness_fechado.py` are the worked reference examples (a 3-constraint wheat/corn/sugarcane planting problem) — copy their structure when building new instances.

## HTTP service (`hardness_service/`)

A FastAPI app that scores candidate solutions over HTTP, **deliberately mirroring the sibling project `sirom`** (<https://github.com/butkeraites/sirom>) so the two compose: sirom *produces* robust solutions, this service *scores* them, sharing the `lb_A, ub_A, lb_b, ub_b, integer_variables` problem schema. When changing the service, check sirom's `sirom/api/` first — `jobs.py`, the error type, and the app/endpoint shape are near-clones (renamed `SIROM_`→`HARDNESS_`).

- **Layering**: `app.py` (endpoints + lifespan) → `service.py` (`compute_hardness` / picklable `run_hardness_job`) → `engines.py` (the only place that imports the root math modules) → root `hardness_fechado` / `hardness_com_sampling`. `schemas.py` holds Pydantic v2 models + validators/caps; `jobs.py` the async `JobManager`; `errors.py` the `HardnessError`; `examples.py` the farmer-problem sample.
- **Two engines** (`options.engine`): `closed_form` (exact `OPUUHardness`; capped at `HARDNESS_CLOSED_FORM_MAX_TERMS` per-constraint *uncertain terms* K, default 20 — the per-constraint power set is the exponential cost driver, not the variable count; the weighted and aggregated modes are linear in m, the aggregated path via the mean-violation identity, while the exponential cross-validation mode `aggregated_fs` is additionally capped at 12 active constraints) and `sampling` (draws scenarios from the intervals → violation tensor → `compute_hardness_batch`; sampling η ≈ the *aggregated* closed-form value, not weighted).
- **Serialization rule**: the math dicts contain numpy arrays and a heavy `details` cache. `engines.py` must `.tolist()` arrays and never surface `details`.
- **Async jobs**: `POST /hardness` → 202 + `job_id`; poll `GET /jobs/{id}`. Executor (`process`/`thread`/`inline`) and store (`memory`/`redis`) are env-selected; tests set `HARDNESS_EXECUTOR=inline`. Run: `uvicorn hardness_service.app:app`.

## Baseline scorers (`baselines/`)

Epic **E4**: every competitor robustness measure the paper positions against, behind **one interface** so the E6 experiment harness ranks them uniformly alongside hardness. `__init__.py` defines `Problem` (the shared `lb_A, ub_A, lb_b, ub_b, integer_variables` interval-LP schema — `Problem.from_schema(payload)` ingests a sirom/`hardness_service` body directly), a `Scorer` (a `name`, a `higher_is_better` direction, and `score(problem, x) -> dict` whose dict always carries a scalar `"value"` for ranking), a `REGISTRY`, and `score(problem, x)` which runs all registered scorers. Each scorer module self-registers (imported at the bottom of `__init__.py`). Shared geometry: `Problem.violation_bounds(x)` returns per-constraint `(inf_g, sup_g)` worst/best-case violations — the same `sup_v g_j = Σ max(lb_A·x, ub_A·x) − lb_b` that `hardness_fechado` uses for β. The **E4 baseline set is complete**: `brittleness.py` (E4-S01, aggregated worst-case Σ max(0,β̂_j), lower=robust), `feasibility.py` (E4-S05 weak/strong/infeasible label, 2/1/0), `nvdic.py` (E4-S02, Cheng et al. 2017 center/halfwidth Total NVDIC — the paper's "closest threat"), `rrf.py` (E4-S03, radius of robust feasibility / per-solution margin), `chance.py` (E4-S04, chance-ε (1−ε)-quantile, exact: inverts the closed-form `F_S`; `chance_sampled` is only a cross-check) + `bw.py` (E4-S04, Roy 2010 / Gabrel 2013 bw-robustness — the only sampling-based one, via the internal `_sampling.py` so `baselines/` stays independent of `experiments/`), `hardness.py` (wraps closed-form weighted+aggregated η). Tests: `tests/test_baselines.py` (conformance + farmer goldens + NVDIC hand-computed values from the paper's eq. 4 + chance/bw fixtures). `tolerance.py` holds the one numeric tolerance of the study (solver residue and score ties); read violations through `Problem.snap`/`violation_bounds`, never raw. H1 (`experiments/h1_divergence.py`) applies the rule in force in the analysis plan (revision R1: exact sign test over grid cells, Holm) and rejects redundancy **only against the radius** (`rrf`), not against brittleness: η shares its best solutions with brittleness whenever a pool has a strongly feasible candidate, and NVDIC is 0 on every nominally feasible one. The plan's original two-condition rule is kept in the JSON as `earlier_criterion`, for the record only. H4 applies the same rule at 0.90, 0.95 and 0.99 (`non_redundant_by_tau0`): at 0.90 only `rrf` and `bw` pass. The original text of `ANALYSIS_PLAN.md` is never edited after a run: errors in it are noted in `BACKLOG.md`, and changes decided after seeing results go in the dated amendment at its end (Γ and radius, 2026-12-28), which is not part of what was fixed in advance.

## Experiment harness (`experiments/`)

Epic **E5**: the seeded data spine the E6 campaign runs on. `sampler.py` (E5-S02) draws scenarios `(A,b)` uniformly from the interval box — the same `A = lb_A + (ub_A-lb_A)·U` convention as `engines.py`/`hardness_com_sampling` — plus `violation_tensor` and a `train_test_split` (for H3); same seed → same draws. `ground_truth.py` (E5-S03) is the **target** every measure is judged against: Monte-Carlo realized violation rate + mean violation magnitude with SciPy bootstrap CIs (NOT a competitor; and it is *not* a valid oracle for the weak/strong label — that's existence, not probability). `generate.py` (E5-S01) builds resource-allocation interval LPs over a grid (n, m, density, width δ; `rim`/`general` modes; continuous/binary) and solves the nominal + worst-case (Soyster) LPs with **CBC via PuLP** to get `nominal`/`robust`/`midpoint` candidate solutions; the farmer instance is a fixed case study. Determinism: `generate_grid(master_seed=20260605)`; `experiments/data/manifest.json` (committed) is the per-instance hash lock, `instances.json` (git-ignored) is regenerable, `python experiments/generate.py --check` verifies. `repro_check.py` (E0-S03) guards one deterministic closed-form value (wired into CI). Needs the `experiments` extra (`make install-experiments`). Tests: `tests/test_experiments.py` (skipped if PuLP/SciPy absent).

## Formal verification (`formal/`)

The formal proofs the paper relies on are the **Lean 4** ones in `lean/` (check with `lean/verificar.sh`; Table `tab:lean` of the paper maps each theorem, proposition and lemma to its Lean name). `formal/` is an earlier, much smaller Agda development (boundedness and the mean-violation identity over an abstract interface for the reals, backlog **Epic E3**); CI still type-checks it, but it is not the audit artifact for the theory.

- **`hardness-formal.agda-lib`** — library config; `depend: standard-library`, `flags: --safe`. **`Everything.agda`** imports every module so one command checks the whole library; add an `import` line for each new module.
- **`Reals/Interface.agda`** — the real-analysis foundation as an abstract `record RealsWithIntegral` (carrier ℝ, order, `sup` for brittleness β, `∫₀¹` for η, plus the monotonicity/bound laws). It uses **no `postulate`s** (forbidden by `--safe`); downstream theorems are written in a module *parameterised* by this record (`module … (R : RealsWithIntegral) where open RealsWithIntegral R`). "Providing the foundation" (E3-S02/S03) = constructing a concrete *instance* of this record.
- **`POSTULATES.md`** — assumption ledger; target state is zero axioms. CI gate (E3-S15, planned): `grep -REn "^[[:space:]]*postulate\b" formal/` must be empty.
- **`Smoke.agda`** — toolchain check only. The provider decision (agda-unimath vs. Bishop reals vs. building the integral) is `docs/adr/0002-agda-reals-foundation.md`.

## Planning & process docs

- **`docs/Study_of_hardness/PAPER_PLAN.md`** — the publication plan (contribution, positioning vs. NVDIC/RRF/bw-robustness, paper §1–8 structure, experiment hypotheses H1–H6). **`BACKLOG.md`** — the execution backlog: 8 epics / 58 stories with acceptance criteria + audit artifacts, derived from the plan.
- The live, interactive backlog (one Obsidian note per story, with a Bases board) is the **canonical tracker** and lives in the author's personal notes, outside this repository, *not* in this repo. `BACKLOG.md` here is its source of truth; if you change one, reconcile the other.
- **`docs/adr/`** — Architecture Decision Records (Nygard format); open one per load-bearing choice. **`REPRODUCE.md`** — pinned toolchain versions + (eventually) the seed registry. **`.github/workflows/ci.yml`** — the three gates above.
- **`docs/Papers/`** — PDFs of the related work the paper positions against (robust/interval-LP literature); reference material for the §2 positioning, not part of any build. Untracked by git (kept local).
- **`docs/Study_of_hardness/proofs/`** — Epic **E2**: the human-readable proofs of the §4 properties (the source of truth that the Agda E3 mechanizes). Each `NN-name.md` maps to a backlog story (E2-S01…S09) and names its E3 counterpart. `check_proofs.py` asserts every closed form a proof claims matches `hardness_fechado.py`/`hardness_com_sampling.py`; it is gated by `tests/test_proofs.py`. The **mean-violation identity** `η_j = 1 − E[Z_j⁺]/β_j` (and aggregate `η = 1 − E[S]/B`) proven in `02-recovery.md`/`07-aggregated.md` is the load-bearing lemma — reuse it before re-deriving from the CDF integral.

## Conventions

- Variable names, docstrings, and comments are in **Portuguese**; identifiers/APIs are English. Match the surrounding language when editing a given file.
- `docs/Study_of_hardness/` is the formal paper (LaTeX, lualatex) with `figures_blockA..D/`; `docs/Aula_Hardness_26112025/` is lecture slides. The code's "Block B / aggregated / weighted" terminology maps directly onto the paper's structure — consult `main.tex` when the math is unclear.
