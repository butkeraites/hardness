"""Tests for the hardness FastAPI layer.

Runs jobs with the synchronous ``inline`` executor so a POST is finished by the
time the test polls for it.
"""

import os

# Must be set before the app's lifespan builds the JobManager.
os.environ["HARDNESS_EXECUTOR"] = "inline"

import copy

import pytest
from fastapi.testclient import TestClient

from hardness_service.app import app
from hardness_service.examples import EXAMPLE_REQUEST


@pytest.fixture
def client():
    with TestClient(app) as test_client:
        yield test_client


def _run(client, body):
    """POST a request and return the polled job record (inline => done)."""
    created = client.post("/hardness", json=body)
    assert created.status_code == 202, created.text
    job_id = created.json()["job_id"]
    polled = client.get(f"/jobs/{job_id}")
    assert polled.status_code == 200, polled.text
    return polled.json()


def test_health(client):
    resp = client.get("/health")
    assert resp.status_code == 200
    assert resp.json() == {"status": "ok"}


def test_root_redirects_to_docs(client):
    resp = client.get("/", follow_redirects=False)
    assert resp.status_code in (302, 307)
    assert resp.headers["location"] == "/docs"


def test_example_is_a_valid_request(client):
    resp = client.get("/example")
    assert resp.status_code == 200
    assert client.post("/hardness", json=resp.json()).status_code == 202


def test_closed_form_weighted_ranks_solutions(client):
    job = _run(client, EXAMPLE_REQUEST)
    assert job["status"] == "succeeded", job
    result = job["result"]
    etas = [r["eta"] for r in result["results"]]
    assert all(0.0 <= e <= 1.0 for e in etas)
    assert etas == sorted(etas, reverse=True)  # ranked, hardest first
    assert result["summary"]["hardest_label"] == result["results"][0]["label"]


def test_closed_form_weighted_farmer_anchor(client):
    """Known value from the math layer: the farmer point eta ~= 0.6944."""
    body = {
        **copy.deepcopy(EXAMPLE_REQUEST),
        "solutions": [{"label": "farmer", "x": [100, 0, 50, 30, 300]}],
    }
    job = _run(client, body)
    assert job["status"] == "succeeded", job
    eta = job["result"]["results"][0]["eta"]
    assert abs(eta - 0.69444) < 1e-3


def test_aggregated_in_range(client):
    body = {
        **copy.deepcopy(EXAMPLE_REQUEST),
        "solutions": [{"label": "farmer", "x": [100, 0, 50, 30, 300]}],
        "options": {"engine": "closed_form", "mode": "aggregated"},
    }
    job = _run(client, body)
    assert job["status"] == "succeeded", job
    eta = job["result"]["results"][0]["eta"]
    assert 0.0 <= eta <= 1.0
    assert abs(eta - 0.7209) < 1e-2


def test_sampling_matches_aggregated(client):
    body = {
        **copy.deepcopy(EXAMPLE_REQUEST),
        "integer_variables": [],
        "solutions": [{"label": "farmer", "x": [100, 0, 50, 30, 300]}],
        "options": {"engine": "sampling", "number_of_scenarios": 40000, "random_state": 0},
    }
    job = _run(client, body)
    assert job["status"] == "succeeded", job
    eta = job["result"]["results"][0]["eta"]
    assert abs(eta - 0.7209) < 0.02  # sampling ~ aggregated


def test_sampling_bootstrap_returns_ci(client):
    body = {
        **copy.deepcopy(EXAMPLE_REQUEST),
        "integer_variables": [],
        "options": {
            "engine": "sampling",
            "number_of_scenarios": 5000,
            "bootstrap": True,
            "n_boot": 200,
            "random_state": 1,
        },
    }
    job = _run(client, body)
    assert job["status"] == "succeeded", job
    for r in job["result"]["results"]:
        assert r["ci_lower"] <= r["eta"] + 1e-9
        assert r["eta"] <= r["ci_upper"] + 1e-9


def test_non_integer_solution_fails(client):
    body = {
        **copy.deepcopy(EXAMPLE_REQUEST),
        "solutions": [{"label": "bad", "x": [100.5, 0, 50, 30, 300]}],
    }
    job = _run(client, body)
    assert job["status"] == "failed"
    assert job["errors"]


def test_dimension_mismatch_returns_422(client):
    bad = {**copy.deepcopy(EXAMPLE_REQUEST), "lb_b": [-200.0, -240.0]}  # one short
    assert client.post("/hardness", json=bad).status_code == 422


def test_solution_wrong_length_returns_422(client):
    bad = {
        **copy.deepcopy(EXAMPLE_REQUEST),
        "solutions": [{"x": [1, 2, 3]}],  # 3 != 5 variables
    }
    assert client.post("/hardness", json=bad).status_code == 422


def test_closed_form_over_terms_cap_returns_422(client):
    # 30 uncertain coefficients all activated by a nonzero solution:
    # K_j = 30 (+1 interval rhs) > CLOSED_FORM_MAX_TERMS default of 20.
    n = 30
    bad = {
        "lb_A": [[0.0] * n],
        "ub_A": [[1.0] * n],
        "lb_b": [1.0],
        "ub_b": [2.0],
        "solutions": [{"x": [1.0] * n}],
        "options": {"engine": "closed_form"},
    }
    assert client.post("/hardness", json=bad).status_code == 422


def test_closed_form_many_vars_few_uncertain_terms_accepted(client):
    # The honest cap is on uncertain terms per constraint, not variables: a
    # 100-variable row with a single interval coefficient is exact and cheap.
    n = 100
    lb = [0.5] * n
    ub = [0.5] * n
    ub[0] = 1.5  # exactly one uncertain coefficient
    body = {
        "lb_A": [lb],
        "ub_A": [ub],
        "lb_b": [10.0],
        "ub_b": [10.0],
        "solutions": [{"x": [1.0] * n}],
        "options": {"engine": "closed_form", "mode": "aggregated"},
    }
    job = client.post("/hardness", json=body)
    assert job.status_code == 202
    result = client.get(f"/jobs/{job.json()['job_id']}").json()
    assert result["status"] == "succeeded"
    eta = result["result"]["results"][0]["eta"]
    assert 0.0 <= eta <= 1.0


def test_aggregated_fs_constraint_cap_returns_422(client):
    # aggregated_fs enumerates 2^m subsets; 13 constraints exceed the cap of 12.
    m = 13
    bad = {
        "lb_A": [[0.5]] * m,
        "ub_A": [[1.5]] * m,
        "lb_b": [1.0] * m,
        "ub_b": [1.0] * m,
        "solutions": [{"x": [1.0]}],
        "options": {"engine": "closed_form", "mode": "aggregated_fs"},
    }
    assert client.post("/hardness", json=bad).status_code == 422


def test_unknown_job_returns_404(client):
    assert client.get("/jobs/does-not-exist").status_code == 404
