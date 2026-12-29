"""Escolha do solver de PL/PLI dos experimentos (``HARDNESS_SOLVER``).

- ``cbc`` (padrao): o CBC embutido no PuLP; onde esse binario nao executa (macOS arm64,
  o PuLP so traz x86), o CBC nativo do pacote ``cbcbox``.
- ``highs``: HiGHS via ``highspy``, usado para medir o quanto a troca de solver move os
  resultados (vertices otimos alternativos => candidatos diferentes).

O limite do CBC conta tempo de CPU, nao de relogio: numa maquina ocupada o relogio cortaria
solucoes antes da hora e mudaria os candidatos. O do HiGHS so conta relogio; use la um limite
de nos (``node_limit``).

Ambos com 1 thread. A tolerancia do estudo (baselines/tolerance.py) cobre os dois.
"""

from __future__ import annotations

import functools
import os
import subprocess
from typing import Optional

import pulp


def solver_name() -> str:
    return os.environ.get("HARDNESS_SOLVER", "cbc")


@functools.lru_cache(maxsize=1)
def _cbc_path() -> Optional[str]:
    """None = binario do PuLP serve; senao, caminho do CBC nativo."""
    bundled = pulp.PULP_CBC_CMD(msg=0).path
    try:
        subprocess.run([bundled, "-quit"], capture_output=True, timeout=30)
        return None
    except OSError:
        pass
    try:
        import cbcbox
    except ImportError as exc:
        raise RuntimeError("O CBC do PuLP nao executa nesta maquina; instale `cbcbox` "
                           "ou use HARDNESS_SOLVER=highs.") from exc
    return os.path.join(os.path.dirname(cbcbox.__file__), "cbc_dist", "bin", "cbc")


def make_solver(time_limit: Optional[float] = None, node_limit: Optional[int] = None):
    name = solver_name()
    if name == "highs":
        if time_limit is not None and node_limit is None:
            raise ValueError("HiGHS: o limite de tempo conta relogio; passe node_limit.")
        extra = {} if node_limit is None else {"mip_max_nodes": node_limit}
        return pulp.HiGHS(msg=False, threads=1, **extra)
    if name != "cbc":
        raise ValueError(f"HARDNESS_SOLVER={name!r}: use 'cbc' ou 'highs'.")
    path = _cbc_path()
    if path is None:
        return pulp.PULP_CBC_CMD(msg=0, timeLimit=time_limit, timeMode="cpu", maxNodes=node_limit)
    return pulp.COIN_CMD(path=path, msg=0, timeLimit=time_limit, timeMode="cpu",
                         maxNodes=node_limit)


def describe() -> str:
    if solver_name() == "highs":
        import highspy
        return f"HiGHS {highspy.Highs().version()}"
    return "CBC (PuLP bundled)" if _cbc_path() is None else "CBC (cbcbox, native)"
