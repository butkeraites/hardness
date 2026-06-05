"""Tests for the E5 experiment harness: sampler, ground truth, and generator.

Skipped automatically if the experiment toolchain (PuLP/SciPy) is not installed,
so the core suite still runs without the `experiments` extra.
"""
import json
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("pulp")
pytest.importorskip("scipy")

from baselines import Problem  # noqa: E402
from experiments import generate, ground_truth as gt_mod  # noqa: E402
from experiments.sampler import sample_scenarios, train_test_split, violation_tensor  # noqa: E402

FARMER = {
    "lb_A": [[-3.0, -1.0, 0.0, 0.0, 0.0], [0.0, 0.0, -3.6, -1.0, 0.0], [0.0, 0.0, 0.0, 0.0, -24.0]],
    "ub_A": [[-2.0, -1.0, 0.0, 0.0, 0.0], [0.0, 0.0, -2.4, -1.0, 0.0], [0.0, 0.0, 0.0, 0.0, -16.0]],
    "lb_b": [-200.0, -240.0, -6000.0], "ub_b": [-200.0, -240.0, -6000.0],
}
FARMER_X = [100.0, 0.0, 50.0, 30.0, 300.0]


# --- sampler (E5-S02) ---

def test_sampler_same_seed_same_draws():
    p = Problem.from_schema(FARMER)
    A1, b1 = sample_scenarios(p, 500, 42)
    A2, b2 = sample_scenarios(p, 500, 42)
    A3, _ = sample_scenarios(p, 500, 43)
    assert np.array_equal(A1, A2) and np.array_equal(b1, b2)
    assert not np.array_equal(A1, A3)
    assert A1.shape == (500, 3, 5) and b1.shape == (500, 3)


def test_train_test_split_partitions():
    p = Problem.from_schema(FARMER)
    (trA, _), (teA, _) = train_test_split(p, 1000, 7, test_frac=0.3)
    assert teA.shape[0] == 300 and trA.shape[0] == 700


def test_violation_tensor_matches_manual():
    p = Problem(lb_A=[[1.0, 2.0]], ub_A=[[1.0, 2.0]], lb_b=[5.0], ub_b=[5.0])
    A, b = sample_scenarios(p, 4, 0)
    g = violation_tensor(p, [1.0, 1.0], A, b)
    assert np.allclose(g, (1.0 * 1 + 2.0 * 1) - 5.0)  # deterministic box -> g == -2 everywhere


# --- ground truth (E5-S03) ---

def test_ground_truth_farmer_matches_analytics():
    p = Problem.from_schema(FARMER)
    gt = gt_mod.ground_truth(p, FARMER_X, n_scenarios=8000, seed=0, n_boot=300)
    rates = gt["per_constraint_rate"]
    assert rates[0] == pytest.approx(0.0)            # wheat: never violated
    assert rates[1] == pytest.approx(1.0)            # corn: always violated (best case 210<240)
    assert 0.4 < rates[2] < 0.6                      # cane: ~half
    assert gt["violation_rate"] == pytest.approx(1.0)  # corn always violated -> always infeasible
    lo, hi = gt["mean_violation_ci"]
    assert lo <= gt["mean_violation"] <= hi


# --- generator (E5-S01) ---

def test_generate_deterministic():
    g1 = generate.generate_grid(master_seed=123, per_cell=1)
    g2 = generate.generate_grid(master_seed=123, per_cell=1)
    assert [i["hash"] for i in g1] == [i["hash"] for i in g2]
    assert all(len(i["solutions"]) >= 1 for i in g1)


def test_generated_robust_not_more_violating():
    """The Soyster 'robust' solution must have realized violation rate <= 'nominal'."""
    insts = [i for i in generate.generate_grid(master_seed=5, per_cell=1) if "case_study" not in i["meta"]]
    checked = 0
    for inst in insts:
        p = Problem.from_schema(inst["problem"])
        by = {s["label"]: s["x"] for s in inst["solutions"]}
        if "nominal" not in by or "robust" not in by:
            continue
        vr_nom = gt_mod.ground_truth(p, by["nominal"], n_scenarios=2000, seed=1, n_boot=100)["violation_rate"]
        vr_rob = gt_mod.ground_truth(p, by["robust"], n_scenarios=2000, seed=1, n_boot=100)["violation_rate"]
        assert vr_rob <= vr_nom + 1e-9, f"robust more violating: {vr_rob} > {vr_nom}"
        checked += 1
    assert checked > 0


def test_committed_manifest_reproduces():
    """The committed manifest regenerates byte-for-byte from its master seed (E5-S01 audit)."""
    man_path = Path(generate.DATA_DIR) / "manifest.json"
    committed = json.loads(man_path.read_text())
    regenerated = generate.manifest(generate.generate_grid())  # default master_seed + per_cell
    assert [r["hash"] for r in regenerated] == [r["hash"] for r in committed]
