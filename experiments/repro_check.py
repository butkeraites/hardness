"""Reproducibility check (backlog E0-S03).

Re-derives one small, fully deterministic result — the closed-form hardness of the
farmer/plantation reference instance — from the core math module and diffs it against
committed golden values. Exits non-zero on any mismatch beyond tolerance.

This is the executable half of the reproducibility manifest: `make repro-check` runs it,
so "the numbers still reproduce" is a checkable gate rather than a promise. The instance is
closed-form and seed-free, so the tolerance is tight (floating-point, not Monte-Carlo).

Run: `python experiments/repro_check.py`  (or `make repro-check`).
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from hardness_fechado import LPIntervalConstraint, OPUUHardness  # noqa: E402

# --- Committed golden values (farmer instance, solution x = [100,0,50,30,300]) ---
# Regenerate intentionally only when the math definition changes, and say so in the commit.
GOLDEN = {
    "eta_weighted": 0.6944444444444444,
    "eta_aggregated": 0.7209302325581395,
    "betas": [0.0, 90.0, 1200.0],
}
TOL = 1e-9


def farmer_instance():
    a_lo = [np.array([-3.0, -1, 0, 0, 0]), np.array([0, 0, -3.6, -1, 0]), np.array([0, 0, 0, 0, -24.0])]
    a_hi = [np.array([-2.0, -1, 0, 0, 0]), np.array([0, 0, -2.4, -1, 0]), np.array([0, 0, 0, 0, -16.0])]
    b = [-200.0, -240.0, -6000.0]
    cons = [LPIntervalConstraint(a_lo[j], a_hi[j], b[j], b[j]) for j in range(3)]
    calc = OPUUHardness(cons, weights=np.array([1 / 3, 1 / 3, 1 / 3]))
    x = np.array([100.0, 0.0, 50.0, 30.0, 300.0])
    w = calc.hardness(x, mode="weighted")
    a = calc.hardness(x, mode="aggregated")
    return {
        "eta_weighted": float(w["eta"]),
        "eta_aggregated": float(a["eta"]),
        "betas": [float(v) for v in w["betas"]],
    }


def main() -> int:
    got = farmer_instance()
    failures = []
    for key in ("eta_weighted", "eta_aggregated"):
        diff = abs(got[key] - GOLDEN[key])
        status = "ok" if diff <= TOL else "MISMATCH"
        if diff > TOL:
            failures.append(f"{key}: got {got[key]!r}, expected {GOLDEN[key]!r} (|d|={diff:.2e})")
        print(f"  {key:<16} {got[key]:.12f}  [{status}]")
    bdiff = max(abs(g - e) for g, e in zip(got["betas"], GOLDEN["betas"]))
    if bdiff > TOL:
        failures.append(f"betas: got {got['betas']}, expected {GOLDEN['betas']}")
    print(f"  {'betas':<16} {got['betas']}  [{'ok' if bdiff <= TOL else 'MISMATCH'}]")

    if failures:
        print("\nrepro-check FAILED:")
        for f in failures:
            print("  -", f)
        return 1
    print("\nrepro-check OK — farmer instance reproduces committed golden values.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
