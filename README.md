# hardness

A continuous, normalized robustness measure (`η ∈ [0, 1]`) for optimization
problems under **interval uncertainty**. Hardness aggregates per-constraint
worst-case violation (brittleness) into a single scalar that ranks feasible
solutions by how resistant they are to uncertainty. See the paper in
`docs/Study_of_hardness/`.

The math lives in two modules:

- `hardness_fechado.py` — exact closed form (generalized Irwin–Hall CDF), with
  `weighted` and `aggregated` modes and integer-variable support.
- `hardness_com_sampling.py` — Monte-Carlo estimation from a violations matrix,
  with bootstrap confidence intervals.

## HTTP service

`hardness_service/` is a FastAPI app (mirroring the sibling project *sirom*)
that scores candidate solutions of an interval optimization problem. It speaks
the same problem schema as sirom — `lb_A, ub_A, lb_b, ub_b, integer_variables` —
so sirom *produces* robust solutions and this service *scores* them.

It exposes two engines: `closed_form` (exact; best for small problems) and
`sampling` (Monte-Carlo; scales out, optional bootstrap CIs). Work runs as
async jobs: `POST /hardness` returns a `job_id`, poll `GET /jobs/{job_id}`.

### Run with Docker

```bash
docker build -t hardness-api .
docker run -p 8000:8000 hardness-api
# open http://localhost:8000/docs

# scale-out variant with Redis-backed job state + multiple workers:
docker compose up
```

### Run locally

```bash
pip install -e ".[api,dev]"      # needs Python >= 3.11
uvicorn hardness_service.app:app --reload
pytest -q
```

### Quickstart

```bash
# 1. Grab a ready-to-POST example (the farmer problem).
curl -s localhost:8000/example > req.json

# 2. Submit it; capture the job id.
JOB=$(curl -s -X POST localhost:8000/hardness -H 'content-type: application/json' -d @req.json | python -c "import sys,json;print(json.load(sys.stdin)['job_id'])")

# 3. Poll for the ranked result.
curl -s localhost:8000/jobs/$JOB
```

The interactive docs at `/docs` render the schema with a prefilled example — the
intended starting point.

### Configuration (env vars)

| Variable | Default | Meaning |
|---|---|---|
| `HARDNESS_EXECUTOR` | `process` | `process` \| `thread` \| `inline` |
| `HARDNESS_JOB_STORE` | `memory` | `memory` \| `redis` (set for multi-worker) |
| `HARDNESS_REDIS_URL` | `redis://localhost:6379/0` | Redis connection |
| `HARDNESS_WORKERS` | `min(cpu, 4)` | Executor pool size |
| `HARDNESS_CLOSED_FORM_MAX_TERMS` | `20` | Cap on uncertain terms per constraint (the closed form is exponential in K_j, not in the variable count; `aggregated_fs` is additionally capped at 12 constraints) |
| `HARDNESS_MAX_VARS` / `_MAX_CONSTRAINTS` / `_MAX_SOLUTIONS` / `_MAX_SCENARIOS` | 200 / 500 / 200 / 100000 | Request size caps |
