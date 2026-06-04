"""The canonical sample request.

Single source of truth for the ``/example`` endpoint, the Swagger "Try it out"
prefill, and the test suite. It is the farmer problem from ``hardness_fechado``:
three interval-uncertain constraints (wheat / corn / sugarcane) over five
decision variables ``[x1, y1, x2, y2, x3]``, with a few candidate solutions to
rank. Constraints are written in canonical ``A.x <= b`` form; e.g. the wheat
requirement ``200 - (v1*x1 + y1) <= 0`` with ``v1 in [2,3]`` becomes the row
``[-v1, -1, 0, 0, 0]`` with ``b = -200``.
"""

from __future__ import annotations

from typing import Any, Dict

EXAMPLE_REQUEST: Dict[str, Any] = {
    "lb_A": [
        [-3.0, -1.0, 0.0, 0.0, 0.0],   # wheat:  -v1 in [-3,-2], -y1
        [0.0, 0.0, -3.6, -1.0, 0.0],   # corn:   -v2 in [-3.6,-2.4], -y2
        [0.0, 0.0, 0.0, 0.0, -24.0],   # cane:   -v3 in [-24,-16]
    ],
    "ub_A": [
        [-2.0, -1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -2.4, -1.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, -16.0],
    ],
    "lb_b": [-200.0, -240.0, -6000.0],
    "ub_b": [-200.0, -240.0, -6000.0],
    "integer_variables": [0, 1, 2, 3, 4],
    "solutions": [
        {"label": "aggressive", "x": [70, 0, 70, 0, 350]},
        {"label": "balanced", "x": [80, 10, 80, 20, 320]},
        {"label": "conservative", "x": [90, 20, 100, 40, 300]},
    ],
    "options": {
        "engine": "closed_form",
        "mode": "weighted",
    },
}
"""A ready-to-POST body for ``POST /hardness`` (ranks three integer solutions)."""
