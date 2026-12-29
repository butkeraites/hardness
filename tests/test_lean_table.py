"""Gate da tabela artigo <-> Lean (``tab:lean`` de ``main.tex``).

Regra do artigo: so e teorema, lema, proposicao ou corolario o que esta provado em ``lean/``.
Estes testes nao compilam o Lean (isso e ``lean/verificar.sh``); conferem que a tabela esta
completa e que cada nome citado existe no arquivo citado.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "docs" / "Study_of_hardness"
LEAN = ROOT / "lean" / "Hardness"

ENUNCIADO = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary)\}(.*?)\\end\{\1\}", re.S)


def _sem_comentarios(texto: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", texto)


def _texto() -> str:
    arquivos = [PAPER / "main.tex", *sorted((PAPER / "sections").glob("*.tex"))]
    return "\n".join(_sem_comentarios(a.read_text(encoding="utf-8")) for a in arquivos)


def _tabela() -> str:
    m = re.search(r"\\begin\{longtable\}.*?\\label\{tab:lean\}(.*?)\\end\{longtable\}", _texto(), re.S)
    assert m, "tab:lean ausente"
    return m.group(1)


def test_todo_enunciado_esta_na_tabela():
    rotulos = []
    for m in ENUNCIADO.finditer(_texto()):
        achado = re.search(r"\\label\{([^}]+)\}", m.group(2))
        assert achado, f"enunciado sem rotulo: {m.group(2)[:80]!r}"
        rotulos.append(achado.group(1))
    assert len(rotulos) >= 15
    faltam = [r for r in rotulos if f"\\ref{{{r}}}" not in _tabela()]
    assert not faltam, f"enunciados sem linha em tab:lean: {faltam}"


def test_a_tabela_so_cita_enunciados():
    citados = set(re.findall(r"\\ref\{([^}]+)\}", _tabela()))
    corpo = "\n".join(m.group(2) for m in ENUNCIADO.finditer(_texto()))
    fora = [r for r in citados if f"\\label{{{r}}}" not in corpo]
    assert not fora, f"tab:lean cita rotulos que nao sao enunciados: {fora}"


def test_todo_nome_lean_existe():
    total = 0
    for linha in _tabela().split(r"\\"):
        for parte in re.split(r"(?=\\leanfile\{)", linha)[1:]:
            arquivo = re.match(r"\\leanfile\{(\w+)\}", parte).group(1)
            fonte = (LEAN / f"{arquivo}.lean").read_text(encoding="utf-8")
            for nome in re.findall(r"\\lean\{([^}]+)\}", parte):
                nome = nome.replace(r"\_", "_")
                total += 1
                assert re.search(rf"^(theorem|lemma) (\S+\.)?{re.escape(nome)}(?=[\s({{\[:])",
                                 fonte, re.M), f"{nome} nao esta em {arquivo}.lean"
    assert total >= 70
