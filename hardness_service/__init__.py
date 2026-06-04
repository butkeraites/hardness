"""HTTP service layer for the hardness robustness measure.

A thin FastAPI application that scores candidate solutions of an optimization
problem under interval uncertainty. The math lives in the repo-root modules
``hardness_fechado`` (exact closed form) and ``hardness_com_sampling``
(Monte-Carlo); this package only adapts them to HTTP.
"""

__version__ = "0.1.0"
