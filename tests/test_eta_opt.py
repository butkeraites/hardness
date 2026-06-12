"""Gate do harness de otimizacao sobre hardness (E9-S13).

Tres garantias, na linha de ``test_tables.py``:
1. os blocos T1-T6 do artefato commitado ``results/eta_opt.json`` passaram;
2. a tabela ``tables/tab_eta_opt.tex`` regenera do artefato (via make_tables --check,
   ja coberto por test_tables; aqui afirmamos que ela existe e e consumida);
3. os numeros citados na prosa da secao "Optimization over hardness" batem com o
   artefato — a classe de falha tabela/texto-divergente das rodadas R1/R2.

Skipped se o artefato nao existe (checkout sem a campanha).
"""
from pathlib import Path

import json

import pytest

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "experiments" / "results" / "eta_opt.json"
SECTION = ROOT / "docs" / "Study_of_hardness" / "sections" / "optimization_over_hardness.tex"
TABLE = ROOT / "docs" / "Study_of_hardness" / "tables" / "tab_eta_opt.tex"

pytestmark = pytest.mark.skipif(not ARTIFACT.exists(),
                                reason="eta_opt artifact not present in this checkout")


def _res():
    return json.loads(ARTIFACT.read_text())


def test_all_blocks_pass():
    res = _res()
    failing = [k for k in ("T1", "T2", "T3", "T4", "T5", "T6", "T7")
               if k in res and not res[k]["pass"]]
    assert res["all_pass"] and not failing, f"failing harness blocks: {failing}"


def test_table_emitted_and_consumed():
    assert TABLE.exists(), "tables/tab_eta_opt.tex missing; run experiments/make_tables.py"
    main_tex = (ROOT / "docs" / "Study_of_hardness" / "main.tex").read_text()
    section = SECTION.read_text() if SECTION.exists() else ""
    assert r"\input{tables/tab_eta_opt}" in main_tex + section, (
        "tab_eta_opt emitted but never \\input by the manuscript")


def test_section_quotes_match_artifact():
    """Toda quantidade citada na prosa da secao regenera do artefato."""
    assert SECTION.exists(), "section file missing"
    text = SECTION.read_text()
    res = _res()
    t3, t4, t5 = res["T3"], res["T4"], res["T5"]

    def money(v: float) -> str:
        return f"{v:,.0f}".replace(",", "{,}")

    # custo Soyster e gap na cauda da curva
    assert money(t3["soyster_cost"]) in text, "Soyster cost in prose diverges from artifact"
    gap_pct = f"{t3['gap_at_tau_max'] * 100:.2f}"
    assert gap_pct in text, f"tail gap {gap_pct}% not quoted as in artifact"

    # maximin sob orcamento apertado
    tau_star = f"{t4['tau_star_tight']:.3f}"
    assert tau_star in text, f"maximin tau*={tau_star} not quoted as in artifact"
    budget_pct = f"{round((1 - t4['budget_tight_factor']) * 100):d}"
    assert (budget_pct + r"\%") in text, "tight-budget percentage diverges from artifact"

    # razoes de criticalidade: spread interior
    spread_pct = f"{t5['interior_spread'] * 100:.2f}"
    assert spread_pct in text, f"interior KKT spread {spread_pct}% not quoted as in artifact"

    # eta_DR: curva RC_DR citada na subsecao (T7)
    if "T7" in res:
        for cost in res["T7"]["rc_dr_costs"]:
            assert money(cost) in text, (
                f"RC_DR cost {money(cost)} in prose diverges from artifact")
