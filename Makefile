# Hardness — developer entry points.
# The four gates below mirror .github/workflows/ci.yml; `make ci` runs all of them.
# PYTHON defaults to the project venv if present, else `python`.

PYTHON ?= $(shell [ -x .venv/bin/python ] && echo .venv/bin/python || echo python)

.PHONY: help ci repro-check test agda paper install install-experiments

help:
	@echo "Targets:"
	@echo "  make repro-check   re-derive the farmer instance and diff vs committed goldens (E0-S03)"
	@echo "  make test          pytest (service + E2 proof gate)"
	@echo "  make agda          agda --safe typecheck of formal/"
	@echo "  make paper         lualatex build of the manuscript"
	@echo "  make ci            all four checks (repro-check, test, agda, paper)"
	@echo "  make install       editable install with api+dev extras"
	@echo "  make install-experiments   add the experiment toolchain (PuLP/CBC, scipy)"

# Executable reproducibility gate (E0-S03): one small deterministic result, diffed.
repro-check:
	$(PYTHON) experiments/repro_check.py

test:
	HARDNESS_EXECUTOR=inline $(PYTHON) -m pytest -q

agda:
	cd formal && agda Everything.agda

paper:
	cd docs/Study_of_hardness && latexmk -lualatex -interaction=nonstopmode main.tex

ci: repro-check test agda paper

install:
	pip install -e ".[api,dev]"

install-experiments:
	pip install -e ".[experiments]"
