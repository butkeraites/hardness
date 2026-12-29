"""Gate anti-staleness das tabelas do paper (referee R2, II.A / Q1).

A R2 encontrou a Table 8 impressa com os numeros da versao anterior enquanto a prosa
citava o artefato regenerado — o mesmo modo de falha do Block B na R1, em novo lugar.
Este teste fecha a classe inteira: regenera cada tables/*.tex a partir dos
results/*.json commitados (via experiments/make_tables.py --check, que compara em vez
de escrever) e falha se qualquer tabela commitada divergir do output do emissor.

Skipped se os artefatos de resultados nao existem (checkout sem a campanha).
"""
from pathlib import Path

import pytest

from experiments import make_tables

RESULTS = Path(make_tables.RESULTS_DIR)
TABLES = Path(make_tables.TABLES_DIR)

EXPECTED_SOURCES = [
    "h1_divergence.json",
    "tolerance_sensitivity.json",
    "case_microgrid_sites.json",
    "h4_head_to_head.json",
    "block_b.json",
    "h3_oos.json",
    "case_microgrid.json",
    "case_cvrp_suite.json",
    "eta_opt.json",
]


@pytest.mark.skipif(
    not all((RESULTS / n).exists() for n in EXPECTED_SOURCES),
    reason="result artifacts not present in this checkout",
)
def test_manuscript_tables_match_artifacts():
    rc = make_tables.main(["--check"])
    assert rc == 0, (
        f"stale manuscript tables vs results/*.json: {make_tables._CHECK_FAILURES}; "
        "run `python experiments/make_tables.py` and commit the regenerated tables"
    )


def test_microgrid_epilogue_quotes_match_artifact():
    """Os numeros citados na prosa do epilogo de otimizacao da microrrede (E9-S14)
    regeneram do artefato — mesma classe de gate de test_eta_opt."""
    import json
    artifact = RESULTS / "case_microgrid.json"
    if not artifact.exists():
        pytest.skip("case_microgrid artifact not present")
    res = json.loads(artifact.read_text())
    if "optimization" not in res:
        pytest.skip("optimization block not yet in artifact (pre-R5 run)")
    opt = res["optimization"]
    text = (TABLES.parent / "main.tex").read_text()

    soyster = f"{opt['soyster_cost']:.1f}"
    assert soyster in text, f"Soyster cost {soyster} not quoted as in artifact"
    mm = opt["maximin"]
    assert f"\\tau^*={mm['tau_star']:.3f}" in text, "maximin tau* diverges from artifact"
    assert f"{mm['solar_cost_share']:.2f}" in text, "solar cost share diverges from artifact"
    z = mm["z_star"]
    assert f"{z[0]:.1f}" in text and f"{z[1]:.1f}" in text, "maximin z* diverges from artifact"
    # precos duais no tau citado (lambda_tau)
    i = opt["taus"].index(opt["lambda_tau"])
    p_summer, p_winter = opt["prices_per_tau"][i]
    assert f"{p_summer:.1f}" in text and f"{p_winter:.1f}" in text, (
        "dual prices at the quoted tau diverge from artifact")


def test_every_emitted_table_is_input_by_main_tex():
    """Toda tabela emitida deve ser consumida via \\input pelo main.tex — uma tabela
    gerada mas nao impressa foi exatamente o buraco da R2 (a companion de magnitude
    existia e nao era citada; a cvrp-breadth existia e a impressa era hardcoded).
    Secoes \\input-adas por main.tex (sections/*.tex) contam como parte dele."""
    main_tex = (TABLES.parent / "main.tex").read_text()
    for sec in sorted((TABLES.parent / "sections").glob("*.tex")):
        main_tex += sec.read_text()
    emitted = sorted(p.stem for p in TABLES.glob("*.tex"))
    # a tabela de non-ranking e citada em caption (numeros ja impressos na caption da
    # Table 3); nao precisa de \input proprio
    optional = {"tab_head_to_head_nonranking"}
    missing = [name for name in emitted
               if name not in optional and f"\\input{{tables/{name}}}" not in main_tex]
    assert not missing, f"emitted tables never \\input by main.tex: {missing}"


def test_microgrid_dual_prices_are_two_sided_derivatives():
    """Preco dual so e derivada se plano e multiplicadores sao unicos: o artefato de
    check_microgrid_prices.py tem de confirmar os precos publicados, em todo tau."""
    import json
    names = ("case_microgrid.json", "check_microgrid_prices.json")
    if not all((RESULTS / n).exists() for n in names):
        pytest.skip("artifacts not present")
    opt, chk = (json.loads((RESULTS / n).read_text()) for n in names)
    by_tau = chk["by_tau"] if "by_tau" in chk else chk
    assert [r["tau"] for r in by_tau] == opt["optimization"]["taus"]
    for r, prices in zip(by_tau, opt["optimization"]["prices_per_tau"]):
        assert r["published"] == prices, "rerun experiments/check_microgrid_prices.py"
        assert all(r["published_confirmed"])
        assert r["cost_rise_at_0p1_mw"] > 0 and r["smallest_singular_value"] > 1e-3
