"""Committed result artifacts must be JSON that any parser accepts.

Python's `json` module accepts `NaN` and `Infinity` as an extension, so a
result file can look fine here while `jq`, `JSON.parse`, `serde_json` and
`encoding/json` all reject it. REPRODUCE.md points reviewers at these files,
so they have to be readable by whatever a reviewer reaches for.
"""

from __future__ import annotations

import json
import math
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parents[1]
RESULTS_DIR = ROOT_DIR / "experiments" / "results"


def _strict_constant(name: str):
    raise ValueError(f"non-finite literal {name!r} is not valid JSON")


def _walk(value, path="$"):
    """Yield (path, value) for every float in a decoded document."""
    if isinstance(value, dict):
        for k, v in value.items():
            yield from _walk(v, f"{path}.{k}")
    elif isinstance(value, list):
        for i, v in enumerate(value):
            yield from _walk(v, f"{path}[{i}]")
    elif isinstance(value, float):
        yield path, value


class ResultsAreStrictJsonTests(unittest.TestCase):
    def setUp(self) -> None:
        self.files = sorted(RESULTS_DIR.glob("*.json"))
        if not self.files:
            self.skipTest("no result artifacts present")

    def test_parse_without_python_extensions(self) -> None:
        """Reject exactly what Python would otherwise wave through."""
        for path in self.files:
            with self.subTest(file=path.name):
                try:
                    json.loads(path.read_text(), parse_constant=_strict_constant)
                except ValueError as exc:
                    self.fail(f"{path.name} is not strict JSON: {exc}")

    def test_no_non_finite_floats_survive_decoding(self) -> None:
        for path in self.files:
            doc = json.loads(path.read_text())
            for where, value in _walk(doc, path.name):
                with self.subTest(file=path.name, at=where):
                    self.assertTrue(
                        math.isfinite(value),
                        f"{where} is {value}; write null instead")

    def test_no_absolute_local_paths(self) -> None:
        """A published artifact should not record where it happened to run."""
        for path in self.files:
            raw = path.read_text()
            with self.subTest(file=path.name):
                self.assertNotIn("/Users/", raw)
                self.assertNotIn("/home/", raw)


if __name__ == "__main__":
    unittest.main()
