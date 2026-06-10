#!/usr/bin/env python3
"""Claims lint (revision R1, backlog E8-S08): ban overclaiming literals from the manuscript.

Scans LaTeX sources (default: docs/Study_of_hardness/main.tex) for phrases the referee
revision retired — e.g. "pre-registered" (the deliverable is paper+code; the analysis plan is
repository evidence, not a third-party registration) and absolute superiority claims the data
do not support. Matching is case-insensitive so sentence-case variants are caught too.

Usage:
    python tools/claims_lint.py [FILE ...]

Output: one ``file:line: banned literal 'X'`` row per hit on stdout.
Exit status: 1 if any hit, 0 otherwise.
Waiver: a line containing the token ``CLAIMS-LINT-ALLOW`` is exempt (use sparingly, e.g. for
a sentence that *quotes* a banned phrase in order to disclaim it).

Stdlib-only by design: CI runs it before latexmk with no extra dependencies.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import List, Tuple

BANNED_LITERALS: List[str] = [
    "pre-registered",
    "preregistered",
    "entire distribution",
    "never worse than any baseline",
    "essentially equal cost",
    "The findings confirm",
    "machine-checked in a companion formalization",
]

WAIVER_TOKEN = "CLAIMS-LINT-ALLOW"

DEFAULT_TARGET = Path(__file__).resolve().parents[1] / "docs" / "Study_of_hardness" / "main.tex"


def scan_file(path: Path) -> List[Tuple[int, str]]:
    """Return (line_number, banned_literal) pairs for every non-waived hit in *path*."""
    hits: List[Tuple[int, str]] = []
    text = path.read_text(encoding="utf-8", errors="replace")
    for lineno, line in enumerate(text.splitlines(), start=1):
        if WAIVER_TOKEN in line:
            continue
        lowered = line.lower()
        for literal in BANNED_LITERALS:
            if literal.lower() in lowered:
                hits.append((lineno, literal))
    return hits


def main(argv: List[str]) -> int:
    targets = [Path(a) for a in argv] if argv else [DEFAULT_TARGET]
    exit_code = 0
    for target in targets:
        if not target.exists():
            print(f"claims_lint: {target}: no such file", file=sys.stderr)
            return 2
        for lineno, literal in scan_file(target):
            print(f"{target}:{lineno}: banned literal '{literal}'")
            exit_code = 1
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
