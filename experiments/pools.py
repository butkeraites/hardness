"""Conjuntos de candidatos gravados em disco: a unica etapa que depende do solver.

Gerar candidatos exige milhares de PL/PLI e devolve vertices que variam com o solver;
pontuar e analisar e deterministico dado o conjunto. Separar as duas etapas permite
(i) reanalisar sem solver, (ii) variar a tolerancia sobre os MESMOS candidatos,
(iii) medir a troca de solver trocando so o arquivo, e (iv) retomar um lote parado.

Arquivos: ``data/pools/<solver>/<nome>.jsonl.gz``, uma linha por instancia.
"""

from __future__ import annotations

import gzip
import json
import os
from pathlib import Path
from typing import Any, Callable, Dict, Iterator, List, Sequence, Tuple

from experiments.solver import describe, solver_name

POOLS_DIR = Path(os.environ.get("HARDNESS_POOLS_DIR",
                                Path(__file__).resolve().parent / "data" / "pools"))


def _read(path: Path) -> List[Dict[str, Any]]:
    if not path.exists():
        return []
    rows = []
    with gzip.open(path, "rt") as fh:
        try:
            for line in fh:
                rows.append(json.loads(line))
        except (EOFError, json.JSONDecodeError):
            pass                       # lote interrompido no meio de uma linha: refaz dali
    return rows


def cached(name: str, tasks: Sequence[Tuple[str, Callable[[], Dict[str, Any]]]]
           ) -> List[Dict[str, Any]]:
    """Devolve uma linha por tarefa ``(chave, funcao)``, gravando cada uma ao terminar e
    reusando as ja gravadas (mesma chave). Com HARDNESS_POOLS_ONLY=1, falta de conjunto e
    erro em vez de nova chamada ao solver (pontuar nunca gera candidatos por engano)."""
    path = POOLS_DIR / solver_name() / f"{name}.jsonl.gz"
    have = {r["key"]: r for r in _read(path)}
    missing = [(k, f) for k, f in tasks if k not in have]
    if missing and os.environ.get("HARDNESS_POOLS_ONLY"):
        raise FileNotFoundError(f"{path.name}: faltam {len(missing)} de {len(tasks)} conjuntos")
    if missing:
        path.parent.mkdir(parents=True, exist_ok=True)
        # Regrava o que se leu inteiro (descarta uma cauda truncada) e continua dali.
        with gzip.GzipFile(path, "wb", mtime=0) as fh:
            for r in have.values():
                fh.write((json.dumps(r) + "\n").encode())
        for key, fn in missing:
            row = {"key": key, "solver": describe(), **fn()}
            have[key] = row
            with gzip.GzipFile(path, "ab", mtime=0) as fh:
                fh.write((json.dumps(row) + "\n").encode())
    return [have[k] for k, _ in tasks]
