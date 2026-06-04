"""Client-safe error type for the hardness service.

The compute layer raises plain ``ValueError`` (e.g. dimension mismatches,
non-integer solutions). The service catches those and re-raises a
:class:`HardnessError` carrying a list of friendly messages, which the job
runner records and the API surfaces. Mirrors sirom's ``SolveError``.
"""

from __future__ import annotations

from typing import List


class HardnessError(Exception):
    """Raised when hardness cannot be computed. Carries client-safe messages."""

    def __init__(self, messages: List[str]):
        self.messages = messages
        super().__init__("; ".join(messages))

    def __reduce__(self):
        # Round-trip through pickle (ProcessPoolExecutor) with the message list
        # intact rather than the joined string.
        return (HardnessError, (self.messages,))
