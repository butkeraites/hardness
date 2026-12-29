"""Seeded interval-LP instance generator across the design grid (backlog E5-S01).

Produces resource-allocation interval LPs — maximize ``c·x`` subject to ``A·x <= b``,
``0 <= x <= U`` (or ``x in {0,1}``) with ``c >= 0``, ``A >= 0``, ``b > 0`` — over a grid
of size ``n``, constraints ``m``, density, and uncertainty width ``δ``, in two modes:
``rim`` (uncertain RHS only) and ``general`` (uncertain matrix). Each instance carries a
few candidate solutions spanning the robustness spectrum, found with CBC via PuLP:

- ``nominal``  — optimum of the midpoint LP (pushed to the nominal boundary, brittle);
- ``robust``   — optimum of the worst-case (Soyster) counterpart ``ub_A·x <= lb_b``;
- ``midpoint`` — the average of the two (an interior candidate).

Everything is seeded from one master seed, so the whole set regenerates byte-for-byte;
``instance_hash`` + the written manifest make that auditable (``--check`` re-derives and
verifies). The farmer instance is registered as a fixed case study.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import warnings
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import pulp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments.solver import make_solver


# PuLP 3.x emits forward-looking PuLP-4.0 DeprecationWarnings (LpVariable / PULP_CBC_CMD)
# on every solve; we pin pulp==3.3.2 and silence them inside _solve_max (revisit at PuLP 4.0).

WIDTHS: Tuple[float, ...] = (0.01, 0.05, 0.10, 0.20, 0.30)
MODES: Tuple[str, ...] = ("rim", "general")
KINDS: Tuple[str, ...] = ("continuous", "binary")
_CAT = {"continuous": "Continuous", "integer": "Integer", "binary": "Binary"}
DATA_DIR = Path(__file__).resolve().parent / "data"


def _solve_max(c: np.ndarray, A: np.ndarray, b: np.ndarray, U: float, cat: str) -> Optional[np.ndarray]:
    """maximize c·x s.t. A·x <= b, 0 <= x <= U (cat sets integrality). None if not optimal."""
    n = len(c)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        prob = pulp.LpProblem("inst", pulp.LpMaximize)
        up = 1 if cat == "Binary" else U
        xs = [pulp.LpVariable(f"x{i}", lowBound=0, upBound=up, cat=cat) for i in range(n)]
        prob += pulp.lpSum(float(c[i]) * xs[i] for i in range(n))
        for j in range(A.shape[0]):
            prob += pulp.lpSum(float(A[j, i]) * xs[i] for i in range(n)) <= float(b[j])
        prob.solve(make_solver())
    if pulp.LpStatus[prob.status] != "Optimal":
        return None
    return np.array([(xs[i].value() or 0.0) for i in range(n)], dtype=float)


def instance_hash(problem: Dict[str, Any]) -> str:
    """Stable 16-hex content hash of an instance's interval data (the manifest key)."""
    keys = ("lb_A", "ub_A", "lb_b", "ub_b", "integer_variables")
    payload = json.dumps({k: problem[k] for k in keys}, sort_keys=True)
    return hashlib.sha256(payload.encode()).hexdigest()[:16]


def generate_instance(n: int, m: int, density: float, width: float, mode: str,
                      kind: str, seed: int) -> Dict[str, Any]:
    """One seeded interval-LP instance with candidate solutions; deterministic given seed."""
    if mode not in MODES:
        raise ValueError(f"mode must be one of {MODES}")
    if kind not in _CAT:
        raise ValueError(f"kind must be one of {tuple(_CAT)}")
    rng = np.random.default_rng(seed)
    c = rng.uniform(1.0, 10.0, n)
    mask = rng.random((m, n)) < density
    A_mid = np.where(mask, rng.uniform(1.0, 5.0, (m, n)), 0.0)
    for j in range(m):  # every constraint must bind at least one variable
        if not A_mid[j].any():
            A_mid[j, int(rng.integers(n))] = float(rng.uniform(1.0, 5.0))
    U = 1.0 if kind == "binary" else 10.0
    b_mid = rng.uniform(0.3, 0.7, m) * (A_mid.sum(axis=1) * U)  # binding limits

    if mode == "general":
        lb_A, ub_A = A_mid * (1.0 - width), A_mid * (1.0 + width)
        lb_b, ub_b = b_mid.copy(), b_mid.copy()
    else:  # rim: uncertain RHS only
        lb_A, ub_A = A_mid.copy(), A_mid.copy()
        lb_b, ub_b = b_mid * (1.0 - width), b_mid * (1.0 + width)

    cat = _CAT[kind]
    x_nom = _solve_max(c, A_mid, b_mid, U, cat)
    x_rob = _solve_max(c, ub_A, lb_b, U, cat)  # worst-case counterpart
    solutions: List[Dict[str, Any]] = []
    if x_nom is not None:
        solutions.append({"label": "nominal", "x": x_nom.tolist()})
    if x_rob is not None:
        solutions.append({"label": "robust", "x": x_rob.tolist()})
    if x_nom is not None and x_rob is not None:
        mid = 0.5 * (x_nom + x_rob)
        if kind != "continuous":
            mid = np.round(mid)
        solutions.append({"label": "midpoint", "x": mid.tolist()})

    integer_vars = list(range(n)) if kind != "continuous" else []
    # Round to 6 decimals so the stored data (and its hash) is stable across platforms:
    # numpy's Generator is not guaranteed bit-identical across architectures for
    # uniform/random, but those differences are sub-ULP and vanish under this rounding.
    rnd = lambda a: np.round(a, 6)
    problem = {
        "lb_A": rnd(lb_A).tolist(), "ub_A": rnd(ub_A).tolist(),
        "lb_b": rnd(lb_b).tolist(), "ub_b": rnd(ub_b).tolist(),
        "integer_variables": integer_vars,
    }
    meta = {"n": n, "m": m, "density": density, "width": width, "mode": mode,
            "kind": kind, "seed": seed, "objective": rnd(c).tolist()}
    return {"problem": problem, "solutions": solutions, "meta": meta, "hash": instance_hash(problem)}


def farmer_case_study() -> Dict[str, Any]:
    """The farmer/plantation instance, registered as a fixed case study (E5-S01)."""
    problem = {
        "lb_A": [[-3.0, -1.0, 0.0, 0.0, 0.0], [0.0, 0.0, -3.6, -1.0, 0.0], [0.0, 0.0, 0.0, 0.0, -24.0]],
        "ub_A": [[-2.0, -1.0, 0.0, 0.0, 0.0], [0.0, 0.0, -2.4, -1.0, 0.0], [0.0, 0.0, 0.0, 0.0, -16.0]],
        "lb_b": [-200.0, -240.0, -6000.0], "ub_b": [-200.0, -240.0, -6000.0],
        "integer_variables": [0, 1, 2, 3, 4],
    }
    solutions = [
        {"label": "aggressive", "x": [70, 0, 70, 0, 350]},
        {"label": "balanced", "x": [80, 10, 80, 20, 320]},
        {"label": "conservative", "x": [90, 20, 100, 40, 300]},
    ]
    meta = {"n": 5, "m": 3, "mode": "general", "kind": "integer", "seed": None, "case_study": "farmer"}
    return {"problem": problem, "solutions": solutions, "meta": meta, "hash": instance_hash(problem)}


def generate_grid(master_seed: int = 20260605, n: int = 6, m: int = 4, density: float = 0.5,
                  widths: Sequence[float] = (0.05, 0.20), modes: Sequence[str] = MODES,
                  kinds: Sequence[str] = KINDS, per_cell: int = 3) -> List[Dict[str, Any]]:
    """A deterministic grid of instances (+ the farmer case study), seeded from master_seed."""
    root = np.random.default_rng(master_seed)
    instances: List[Dict[str, Any]] = [farmer_case_study()]
    for kind in kinds:
        for mode in modes:
            for width in widths:
                for _ in range(per_cell):
                    seed = int(root.integers(0, 2**31 - 1))
                    instances.append(generate_instance(n, m, density, width, mode, kind, seed))
    return instances


def manifest(instances: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """The audit artifact: one row per instance (hash + cell params), no heavy data."""
    rows = []
    for inst in instances:
        meta = inst["meta"]
        rows.append({
            "hash": inst["hash"],
            "case_study": meta.get("case_study"),
            "kind": meta.get("kind"), "mode": meta.get("mode"), "width": meta.get("width"),
            "n": meta.get("n"), "m": meta.get("m"), "seed": meta.get("seed"),
            "n_solutions": len(inst["solutions"]),
        })
    return rows


def _main() -> int:
    ap = argparse.ArgumentParser(description="Generate the interval-LP instance grid.")
    ap.add_argument("--master-seed", type=int, default=20260605)
    ap.add_argument("--per-cell", type=int, default=3)
    ap.add_argument("--check", action="store_true",
                    help="regenerate and verify hashes match data/manifest.json")
    args = ap.parse_args()

    instances = generate_grid(master_seed=args.master_seed, per_cell=args.per_cell)
    man = manifest(instances)
    DATA_DIR.mkdir(exist_ok=True)
    man_path = DATA_DIR / "manifest.json"

    if args.check:
        committed = json.loads(man_path.read_text())
        ok = [r["hash"] for r in committed] == [r["hash"] for r in man]
        print("manifest reproduces" if ok else "MANIFEST MISMATCH — generator output changed")
        return 0 if ok else 1

    man_path.write_text(json.dumps(man, indent=2) + "\n")
    (DATA_DIR / "instances.json").write_text(json.dumps(instances) + "\n")
    print(f"wrote {len(instances)} instances ({sum(r['n_solutions'] for r in man)} solutions) "
          f"to {DATA_DIR}/ ; manifest has {len(man)} rows")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
