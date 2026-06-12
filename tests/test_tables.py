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
