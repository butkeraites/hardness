"""FastAPI application exposing the hardness measure over HTTP.

Endpoints:

* ``GET  /``            -> redirect to the interactive docs
* ``GET  /health``      -> liveness probe
* ``GET  /example``     -> a ready-to-POST sample request
* ``POST /hardness``    -> enqueue a hardness computation, returns 202 + job id
* ``GET  /jobs/{id}``   -> poll a job's status/result
* ``GET  /jobs``        -> list submitted jobs

The interactive docs at ``/docs`` are the intended starting point: they render
the request schema with field-level explanations and a prefilled working
example, so callers never need to read the source.
"""

from __future__ import annotations

from contextlib import asynccontextmanager

from fastapi import FastAPI, Request, status
from fastapi.responses import JSONResponse, RedirectResponse

from .examples import EXAMPLE_REQUEST
from .jobs import JobManager
from .schemas import (
    HardnessRequest,
    HardnessResponse,
    JobCreatedResponse,
    JobStatus,
    JobStatusResponse,
)

DESCRIPTION = """
**Hardness** scores how robust each candidate solution of an optimization
problem is to *interval* uncertainty in its coefficients. It returns a single
number `eta` in `[0, 1]` per solution — higher is more robust.

Problems are stated as `A.x <= b` where each coefficient is drawn from an
interval `[lb_A, ub_A]` and each right-hand side from `[lb_b, ub_b]` (the same
shape sirom uses, so a sirom problem can be scored directly). You also send the
set of `solutions` to evaluate.

Two engines: `closed_form` (exact, for small problems) and `sampling`
(Monte-Carlo, scales out, supports bootstrap confidence intervals).

**Quickstart:** `GET /example` → paste the body into `POST /hardness` (use *Try
it out* below) → poll `GET /jobs/{job_id}` until `succeeded`.
"""


@asynccontextmanager
async def lifespan(app: FastAPI):
    app.state.jobs = JobManager()
    try:
        yield
    finally:
        app.state.jobs.shutdown()


app = FastAPI(
    title="Hardness API",
    version="0.1.0",
    description=DESCRIPTION,
    lifespan=lifespan,
)


@app.get("/", include_in_schema=False)
def root() -> RedirectResponse:
    return RedirectResponse(url="/docs")


@app.get("/health", tags=["meta"], summary="Liveness probe")
def health() -> dict:
    return {"status": "ok"}


@app.get(
    "/example",
    tags=["hardness"],
    summary="A ready-to-POST sample request",
    response_model=HardnessRequest,
)
def example() -> dict:
    return EXAMPLE_REQUEST


@app.post(
    "/hardness",
    tags=["hardness"],
    summary="Submit a problem + solutions to score",
    status_code=status.HTTP_202_ACCEPTED,
    response_model=JobCreatedResponse,
)
def hardness(request_body: HardnessRequest, request: Request) -> JobCreatedResponse:
    jobs: JobManager = request.app.state.jobs
    job_id = jobs.submit(request_body.model_dump())
    current = jobs.get(job_id) or {"status": JobStatus.pending}
    return JobCreatedResponse(
        job_id=job_id,
        status=current["status"],
        result_url=str(request.url_for("get_job", job_id=job_id)),
    )


@app.get(
    "/jobs/{job_id}",
    tags=["hardness"],
    summary="Poll a job's status and result",
    response_model=JobStatusResponse,
    responses={404: {"description": "Unknown job id"}},
)
def get_job(job_id: str, request: Request) -> JSONResponse:
    jobs: JobManager = request.app.state.jobs
    record = jobs.get(job_id)
    if record is None:
        return JSONResponse(
            status_code=status.HTTP_404_NOT_FOUND,
            content={"detail": f"No job with id {job_id!r}."},
        )
    result = record["result"]
    response = JobStatusResponse(
        job_id=job_id,
        status=record["status"],
        result=HardnessResponse(**result) if result is not None else None,
        errors=record["errors"],
    )
    return JSONResponse(content=response.model_dump(exclude_none=True))


@app.get("/jobs", tags=["hardness"], summary="List submitted jobs")
def list_jobs(request: Request) -> list:
    jobs: JobManager = request.app.state.jobs
    return jobs.list_jobs()
