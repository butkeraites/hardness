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
| Agda | 2.6.4.3 (CI gate) | `formal/` typecheck |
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

# 1. Proofs
cd formal && agda Everything.agda          # exits 0, prints nothing

# 2. Tests
pip install -e ".[api,dev]"
HARDNESS_EXECUTOR=inline pytest -q

# 3. Paper
cd docs/Study_of_hardness && latexmk -lualatex main.tex
```

`make ci` runs all four (repro-check, test, agda, paper); `make install-experiments` adds the
experiment toolchain (`pip install -e ".[experiments]"` — PuLP/CBC + SciPy).

## Seed registry

Each experiment registers its master seed here so every figure and table is regenerable.

| Artifact | Master seed | Notes |
|---|---|---|
| Instance grid (`experiments/generate.py`) | `20260605` | `generate_grid()` default; `experiments/data/manifest.json` is the committed hash lock. `python experiments/generate.py --check` re-derives and verifies. |

The generated `experiments/data/instances.json` is git-ignored (regenerable from the master seed via
`python experiments/generate.py`); the manifest of per-instance hashes is committed.
