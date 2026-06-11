"""Cost — the trivial 'rank by spend' competitor (R1, referee Major 7).

The submitted microgrid case study was confounded: the realized-robustness ranking
coincided exactly with the capital-cost ranking, so "more spend, more robust" explained
the headline as well as hardness did. The honest fix is to make cost an *explicit*
competitor column: on cost-graded plans it reproduces the referee's rho = 1.00 verbatim
(the confound is named, not hidden); on a genuine iso-cost frontier it is constant and
therefore formally non-ranking — the same degeneracy treatment NVDIC receives.

Cost needs the objective/cost vector, which :class:`Problem` does not carry, so this is
a *scorer factory*: case scripts call ``make_cost_scorer(cost_vector)`` and register the
result for their run (the registry supports runtime registration).
"""

from __future__ import annotations

from typing import Any, Dict, Sequence

import numpy as np

from . import Scorer, register


def make_cost_scorer(cost_vector: Sequence[float], name: str = "cost") -> Scorer:
    """Build and register a scorer ranking solutions by total cost ``cost . x``
    (lower = preferred; robustness-agnostic by construction)."""
    c = np.asarray(cost_vector, dtype=float).reshape(-1)

    def _cost(problem, x: np.ndarray) -> Dict[str, Any]:
        x = np.asarray(x, dtype=float).reshape(-1)
        if x.shape[0] != c.shape[0]:
            raise ValueError(f"cost vector has {c.shape[0]} entries, solution {x.shape[0]}.")
        value = float(c @ x)
        return {"value": value, "cost": value}

    return register(Scorer(
        name=name,
        higher_is_better=False,
        fn=_cost,
        description="Total cost c.x of the plan; lower preferred. The 'more spend, "
                    "more robust' confound made explicit as a competitor.",
    ))
