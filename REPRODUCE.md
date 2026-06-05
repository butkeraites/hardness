# Reproducibility & pinned versions

This file pins the toolchain so results and proofs reproduce from a clean checkout (backlog E0-S03;
seeded experiment registry is added when E5/E6 land). CI (`.github/workflows/ci.yml`) is the canonical
environment — these versions match it.

## Toolchain

| Component | Version | Used by |
|---|---|---|
| Python | 3.11 | math modules + `hardness_service` |
| Install | `pip install -e ".[api,dev]"` | tests need the `api` + `dev` extras |
| Solver | CBC via PuLP (added with E4/E5) | LP/MIP side of the experiments |
| Agda | 2.6.4.3 | `formal/` typecheck |
| agda-stdlib | recommended for Agda 2.6.4.3 | `formal/` (`depend: standard-library`) |
| LaTeX | TeX Live (lualatex) | `docs/Study_of_hardness/main.tex` |

> The Agda/stdlib versions may be bumped when the reals provider is chosen (see
> `docs/adr/0002-agda-reals-foundation.md`); update this table and the CI workflow together.

## Reproduce locally

```sh
# 1. Proofs
cd formal && agda Everything.agda          # exits 0, prints nothing

# 2. Tests
pip install -e ".[api,dev]"
HARDNESS_EXECUTOR=inline pytest -q

# 3. Paper
cd docs/Study_of_hardness && latexmk -lualatex main.tex
```

## Seed registry

_Empty until the experiment harness lands (E5-S01 / E6-S00). Each experiment will register its master
seed here so every figure and table is regenerable._
