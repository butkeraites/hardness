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


# --- misspecified evaluation distributions (R1, referee Major 3) ---

def test_eval_dists_uniform_byte_identical():
    """dist='uniform' must reproduce the historical sampler byte-for-byte."""
    from experiments.sampler import sample_scenarios_dist
    p = Problem.from_schema(FARMER)
    A1, b1 = sample_scenarios(p, 300, 7)
    A2, b2 = sample_scenarios_dist(p, 300, 7, dist="uniform")
    assert np.array_equal(A1, A2) and np.array_equal(b1, b2)


def test_eval_dists_deterministic_and_in_box():
    """Every registered evaluation distribution is seeded-deterministic and in-box."""
    from experiments.sampler import EVAL_DISTS, sample_scenarios_dist
    p = Problem.from_schema(FARMER)
    for name, kw in EVAL_DISTS.items():
        A1, b1 = sample_scenarios_dist(p, 400, 11, **kw)
        A2, b2 = sample_scenarios_dist(p, 400, 11, **kw)
        assert np.array_equal(A1, A2) and np.array_equal(b1, b2), name
        assert (A1 >= p.lb_A - 1e-12).all() and (A1 <= p.ub_A + 1e-12).all(), name
        assert (b1 >= p.lb_b - 1e-12).all() and (b1 <= p.ub_b + 1e-12).all(), name


def test_copula_marginals_stay_uniform():
    """The factor copula misspecifies only the dependence: marginals stay U[lb,ub]."""
    from scipy.stats import kstest
    from experiments.sampler import sample_scenarios_dist
    p = Problem.from_schema(FARMER)
    A, _ = sample_scenarios_dist(p, 8000, 23, dist="factor_copula", rho=0.9)
    # First uncertain coefficient of row 0: A[:,0,0] ~ U[-3,-2].
    u = (A[:, 0, 0] - (-3.0)) / 1.0
    assert kstest(u, "uniform").pvalue > 0.01


def test_dist_seed_stable():
    from experiments.sampler import dist_seed
    assert dist_seed(100, "copula_r05") == dist_seed(100, "copula_r05")
    assert dist_seed(100, "copula_r05") != dist_seed(100, "adversarial_e10")


def test_ground_truth_dist_passthrough():
    """Adversarial evaluation cannot make solutions look MORE feasible."""
    p = Problem.from_schema(FARMER)
    base = gt_mod.ground_truth(p, FARMER_X, n_scenarios=4000, seed=3, n_boot=1)
    adv = gt_mod.ground_truth(p, FARMER_X, n_scenarios=4000, seed=3, n_boot=1,
                              dist="adversarial", dist_params={"eps": 0.25})
    assert base["dist"] == "uniform" and adv["dist"] == "adversarial"
    assert adv["mean_violation"] >= base["mean_violation"] - 1e-9


# --- shared stats utilities (R1, referee Major 6) ---

def test_cluster_bootstrap_and_sign_test():
    from experiments._stats import (cluster_bootstrap_median, per_cell_medians,
                                    sign_test_redundancy)
    rng = np.random.default_rng(0)
    cells = np.repeat(np.arange(8), 25)
    vals = rng.normal(0.7, 0.1, size=cells.size)
    summ, boot = cluster_bootstrap_median(vals, cells, n_boot=500, seed=1)
    assert summ["ci_lower"] <= summ["median"] <= summ["ci_upper"]
    assert summ["n_cells"] == 8 and boot.size == 500
    cm = per_cell_medians(vals, cells)
    st = sign_test_redundancy(cm, tau0=0.95)
    assert st["test"].startswith("exact binomial sign test")
    assert st["p_value"] < 0.05  # all 8 cell medians ~0.7 < 0.95
    st_high = sign_test_redundancy(np.full(8, 0.99), tau0=0.95)
    assert st_high["p_value"] == 1.0


def test_material_reversals_definition():
    from experiments._stats import material_reversals
    eta = np.array([0.2, 0.9])
    other = np.array([1.0, 0.0])  # baseline prefers solution 0, eta prefers solution 1
    res = material_reversals(eta, other)
    assert res["n_reversals"] == 1 and res["best"]["i_other_prefers"] == 0
    none = material_reversals(np.array([0.2, 0.9]), np.array([0.0, 1.0]))
    assert none["n_reversals"] == 0
