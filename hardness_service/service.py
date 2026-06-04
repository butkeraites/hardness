"""Run a hardness request end-to-end and shape the result for HTTP clients.

The single boundary between the HTTP layer and the math: it dispatches to the
selected engine, ranks the solutions by hardness, and builds a clean response.
``run_hardness_job`` is the picklable (dict in, dict out) entry point a job
runner calls in a thread, child process, or inline.
"""

from __future__ import annotations

import time
from typing import Any, Dict, List

from . import engines
from .errors import HardnessError
from .schemas import (
    Engine,
    HardnessRequest,
    HardnessResponse,
    HardnessResult,
    HardnessSummary,
)


def compute_hardness(request: HardnessRequest) -> HardnessResponse:
    """Score every candidate solution and return them ranked by hardness.

    Raises :class:`HardnessError` with client-safe messages if the math rejects
    the input or fails mid-run.
    """
    opts = request.options
    started = time.time()
    log: List[str] = []
    candidates = [(sol.label or f"sol_{i}", sol.x) for i, sol in enumerate(request.solutions)]

    try:
        if opts.engine == Engine.closed_form:
            rows = engines.closed_form(
                request.lb_A,
                request.ub_A,
                request.lb_b,
                request.ub_b,
                request.integer_variables,
                request.weights,
                candidates,
                mode=opts.mode.value,
                binary=opts.binary,
            )
            log.append(f"closed_form engine, mode={opts.mode.value}")
        else:
            rows = engines.sampling(
                request.lb_A,
                request.ub_A,
                request.lb_b,
                request.ub_b,
                candidates,
                number_of_scenarios=opts.number_of_scenarios,
                bootstrap=opts.bootstrap,
                n_boot=opts.n_boot,
                ci=opts.ci,
                random_state=opts.random_state,
            )
            log.append(
                f"sampling engine, scenarios={opts.number_of_scenarios}, "
                f"bootstrap={opts.bootstrap}"
            )
    except HardnessError:
        raise
    except ValueError as exc:
        # Math-layer validation failures (dimension mismatch, non-integer, ...).
        raise HardnessError([str(exc)])
    except Exception as exc:  # noqa: BLE001 - convert any run failure to safe text
        raise HardnessError(
            [f"Hardness computation failed unexpectedly ({type(exc).__name__})."]
        )

    results = [HardnessResult(**row) for row in rows]
    results.sort(key=lambda r: r.eta, reverse=True)

    n_constraints = len(request.lb_A)
    n_vars = len(request.lb_A[0])
    hardest = results[0]
    summary = HardnessSummary(
        engine=opts.engine.value,
        mode=opts.mode.value if opts.engine == Engine.closed_form else None,
        n_variables=n_vars,
        n_constraints=n_constraints,
        n_solutions=len(results),
        hardest_label=hardest.label,
        hardest_eta=hardest.eta,
        runtime_seconds=round(time.time() - started, 4),
    )

    return HardnessResponse(
        results=results,
        summary=summary,
        warnings=[],
        log=log if opts.include_log else None,
    )


def run_hardness_job(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Job entry point: take a plain dict, return a plain dict.

    Picklable so it can run in a ``ProcessPoolExecutor`` child. Re-validates the
    payload (cheap) to apply schema defaults.
    """
    request = HardnessRequest(**payload)
    return compute_hardness(request).model_dump()
