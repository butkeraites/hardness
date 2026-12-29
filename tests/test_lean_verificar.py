"""``lean/verificar.sh`` sem argumentos recusa, antes de compilar, uma pasta com módulo faltando.

Usa um repositório temporário e um ``no-conteiner.sh`` falso, que só deixa um arquivo quando é
chamado: não precisa de Docker nem de Lean.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "lean" / "verificar.sh"

pytestmark = pytest.mark.skipif(not (shutil.which("git") and shutil.which("bash")),
                                reason="precisa de git e bash")


def _git(raiz: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com",
                    "-c", "commit.gpgsign=false", *args], cwd=raiz, check=True, capture_output=True)


@pytest.fixture
def lean(tmp_path: Path) -> Path:
    pasta = tmp_path / "lean"
    (pasta / "Hardness").mkdir(parents=True)
    shutil.copy(SCRIPT, pasta / "verificar.sh")
    (pasta / "no-conteiner.sh").write_text('#!/usr/bin/env bash\ntouch "$(dirname "$0")/compilou"\n')
    (pasta / "no-conteiner.sh").chmod(0o755)
    (pasta / "Hardness" / "Base.lean").write_text("")
    # ninguem importa Folha: a compilacao sozinha nao notaria a falta
    (pasta / "Hardness" / "Folha.lean").write_text("import Hardness.Base\n")
    _git(tmp_path, "init", "-q")
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "base")
    return pasta


def _roda(lean: Path) -> tuple[int, str, bool]:
    r = subprocess.run(["bash", str(lean / "verificar.sh")], capture_output=True, text=True)
    return r.returncode, r.stdout, (lean / "compilou").exists()


def test_completo_passa(lean: Path):
    codigo, saida, compilou = _roda(lean)
    assert codigo == 0 and compilou
    assert "APROVADO: Hardness/Base.lean Hardness/Folha.lean" in saida


def test_modulo_sem_dependentes_faltando(lean: Path):
    (lean / "Hardness" / "Folha.lean").unlink()
    codigo, saida, compilou = _roda(lean)
    assert codigo != 0 and not compilou
    assert "Hardness/Folha.lean" in saida


def test_remocao_so_no_indice(lean: Path):
    _git(lean, "rm", "-q", "Hardness/Folha.lean")
    codigo, saida, compilou = _roda(lean)
    assert codigo != 0 and not compilou
    assert "Hardness/Folha.lean" in saida


def test_pasta_vazia(lean: Path):
    for f in (lean / "Hardness").iterdir():
        f.unlink()
    codigo, saida, compilou = _roda(lean)
    assert codigo != 0 and not compilou
    assert "nenhum módulo" in saida


def test_modulo_novo_fora_do_git_entra(lean: Path):
    (lean / "Hardness" / "Novo.lean").write_text("")
    codigo, saida, compilou = _roda(lean)
    assert codigo == 0 and compilou
    assert "Hardness/Novo.lean" in saida


def test_fora_do_git(lean: Path):
    shutil.rmtree(lean.parent / ".git")
    codigo, _, compilou = _roda(lean)
    assert codigo != 0 and not compilou
