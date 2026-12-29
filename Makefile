# Hardness — developer entry points.
# The four gates below mirror .github/workflows/ci.yml; `make ci` runs all of them.
# PYTHON defaults to the project venv if present, else `python`.

PYTHON ?= $(shell [ -x .venv/bin/python ] && echo .venv/bin/python || echo python)

.PHONY: help ci repro-check test agda paper install install-experiments \
        experiments experiments-grid experiments-h experiments-blocks \
        experiments-cases experiments-suite experiments-tolerance experiments-tables

help:
	@echo "Targets:"
	@echo "  make repro-check   re-derive the farmer instance and diff vs committed goldens (E0-S03)"
	@echo "  make test          pytest (service + E2 proof gate)"
	@echo "  make agda          agda --safe typecheck of formal/"
	@echo "  make paper         lualatex build of the manuscript"
	@echo "  make ci            all four checks (repro-check, test, agda, paper)"
	@echo "  make install       editable install with api+dev extras"
	@echo "  make install-experiments   add the experiment toolchain (PuLP/CBC, scipy)"
	@echo ""
	@echo "Campaign (R1; full regeneration of every paper artifact — hours, run manually):"
	@echo "  make experiments-grid     regenerate + verify the instance manifest"
	@echo "  make experiments-h        h1 (divergence), h2, h3 (OOS, all eval dists), h4 (head-to-head)"
	@echo "  make experiments-blocks   block_b (signed Block-B regen), block_d (runtime, exploratory)"
	@echo "  make experiments-cases    microgrid (iso-cost frontier) + CVRP detailed"
	@echo "  make experiments-suite    CVRP breadth suite (parallel; longest job)"
	@echo "  make experiments-tables   emit docs/Study_of_hardness/tables/*.tex from results/"
	@echo "  make experiments          all of the above, in order"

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

# ------------- R1 experiment campaign (manual; CI runs only the fast smokes) -------------

experiments-grid:
	$(PYTHON) experiments/generate.py --check

experiments-h:
	$(PYTHON) experiments/h1_divergence.py
	$(PYTHON) experiments/h2_correlation.py
	$(PYTHON) experiments/h3_oos.py
	$(PYTHON) experiments/h4_head_to_head.py
	$(PYTHON) experiments/agg_nonmonotone.py
	$(PYTHON) experiments/check_mean_objective.py

experiments-blocks:
	$(PYTHON) experiments/block_b.py
	$(PYTHON) experiments/block_d.py

experiments-cases:
	$(PYTHON) experiments/case_microgrid.py
	$(PYTHON) experiments/check_microgrid_prices.py
	$(PYTHON) experiments/case_microgrid_sites.py
	$(PYTHON) experiments/case_cvrp.py

experiments-suite:
	$(PYTHON) experiments/case_cvrp.py --suite

# Needs the cached candidate pools of every experiment above; each part takes minutes.
experiments-tolerance:
	for p in residue h1 h4 cvrp; do $(PYTHON) experiments/tolerance_sensitivity.py --part $$p || exit 1; done

experiments-tables:
	$(PYTHON) experiments/make_tables.py

experiments: experiments-grid experiments-h experiments-blocks experiments-cases experiments-suite experiments-tolerance experiments-tables
