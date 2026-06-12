"""Process gates for revision R1 (backlog E8-S07/E8-S08).

Two audits:

1. ``tools/claims_lint.py`` behaves as specified — flags banned literals with
   ``file:line`` output and exit 1, honors the inline ``CLAIMS-LINT-ALLOW`` waiver,
   and passes clean files. (Deliberately NOT asserted against ``main.tex`` here:
   the manuscript only passes the lint after the Phase-2 rewrite; CI runs the lint
   on ``main.tex`` directly in the paper job.)

2. Seed-registry audit — every ``experiments/*.py`` script that defines a
   master-seed constant must be named in ``REPRODUCE.md``'s seed registry.

   Heuristic for "defines a master-seed constant" (documented here, mirrored in
   ``REPRODUCE.md``): a line whose left-hand side is a top-level UPPER_CASE
   assignment target (single or tuple) containing ``SEED`` — e.g. ``EVAL_SEED = 99_991``
   or ``HARD_SCEN, HARD_SEED = 4000, 20260608`` — or a ``master_seed`` parameter /
   variable with a literal numeric default — e.g. ``master_seed: int = 20260605``.
   Seeds *derived* from a registered master (``seed=master_seed + idx``) do not
   need their own row; the registry documents the offset rule instead.
"""

from __future__ import annotations

import importlib.util
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLAIMS_LINT = ROOT / "tools" / "claims_lint.py"
EXPERIMENTS_DIR = ROOT / "experiments"
REPRODUCE = ROOT / "REPRODUCE.md"


# ---------------------------------------------------------------------------
# (a) claims_lint scanner
# ---------------------------------------------------------------------------

def _run_lint(*paths: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(CLAIMS_LINT), *map(str, paths)],
        capture_output=True, text=True,
    )


def test_claims_lint_flags_banned_literals(tmp_path):
    bad = tmp_path / "bad.tex"
    bad.write_text(
        "This protocol was pre-registered in advance.\n"
        "Plain sentence.\n"
        "Our measure reads the ENTIRE DISTRIBUTION of violations.\n",
        encoding="utf-8",
    )
    proc = _run_lint(bad)
    assert proc.returncode == 1
    assert f"{bad}:1: banned literal 'pre-registered'" in proc.stdout
    assert f"{bad}:3: banned literal 'entire distribution'" in proc.stdout  # case-insensitive
    assert ":2:" not in proc.stdout


def test_claims_lint_honors_waiver_token(tmp_path):
    waived = tmp_path / "waived.tex"
    waived.write_text(
        "We no longer say ``pre-registered'' anywhere. % CLAIMS-LINT-ALLOW (quoted to disclaim)\n",
        encoding="utf-8",
    )
    proc = _run_lint(waived)
    assert proc.returncode == 0
    assert proc.stdout == ""


def test_claims_lint_passes_clean_file(tmp_path):
    clean = tmp_path / "clean.tex"
    clean.write_text("The analysis plan fixed the thresholds before the runs.\n", encoding="utf-8")
    proc = _run_lint(clean)
    assert proc.returncode == 0
    assert proc.stdout == ""


def test_claims_lint_importable_scan_function(tmp_path):
    """The scanner is also importable (scan_file) for programmatic use."""
    spec = importlib.util.spec_from_file_location("claims_lint", CLAIMS_LINT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    f = tmp_path / "x.tex"
    f.write_text("The findings confirm everything.\n", encoding="utf-8")
    assert mod.scan_file(f) == [(1, "The findings confirm")]


# ---------------------------------------------------------------------------
# (b) seed-registry audit
# ---------------------------------------------------------------------------

# LHS is one or more UPPER_CASE names (tuple assignments allowed), one containing SEED.
_UPPER_SEED_ASSIGN = re.compile(
    r"^\s*[A-Z0-9_]+(?:\s*,\s*[A-Z0-9_]+)*\s*=", flags=re.MULTILINE
)
_MASTER_SEED_DEFAULT = re.compile(r"\bmaster_seed\s*(?::\s*int\s*)?=\s*\d")


def _defines_master_seed(path: Path) -> bool:
    text = path.read_text(encoding="utf-8")
    for line in text.splitlines():
        m = _UPPER_SEED_ASSIGN.match(line)
        if m and "SEED" in m.group(0):
            return True
        if _MASTER_SEED_DEFAULT.search(line):
            return True
    return False


def test_every_seeded_experiment_is_in_the_seed_registry():
    registry_text = REPRODUCE.read_text(encoding="utf-8")
    seeded = sorted(
        p.name for p in EXPERIMENTS_DIR.glob("*.py")
        if p.name != "__init__.py" and _defines_master_seed(p)
    )
    assert seeded, "heuristic found no seeded experiment scripts — audit regex is broken"
    missing = [name for name in seeded if name not in registry_text]
    assert not missing, (
        f"seeded experiment scripts missing from REPRODUCE.md seed registry: {missing} "
        "(add one row per artifact with its master seed(s) and offset rule)"
    )


# ---------------------------------------------------------------------------
# (c) R5 manuscript grep gates (E10-S40)
# ---------------------------------------------------------------------------

MAIN_TEX = ROOT / "docs" / "Study_of_hardness" / "main.tex"
SECTIONS_DIR = ROOT / "docs" / "Study_of_hardness" / "sections"


def _manuscript_text() -> str:
    text = MAIN_TEX.read_text()
    for sec in sorted(SECTIONS_DIR.glob("*.tex")) if SECTIONS_DIR.exists() else []:
        text += sec.read_text()
    return text


def test_no_revision_history_prose_in_manuscript():
    """R4 exigiu purgar a prosa de historico de revisao; este gate impede regressao."""
    banned = re.compile(r"submitted version|revised analysis|the revision computes",
                        re.IGNORECASE)
    hits = [f"{i}: {line.strip()}"
            for i, line in enumerate(_manuscript_text().splitlines(), 1)
            if banned.search(line)]
    assert not hits, f"revision-history prose found in manuscript: {hits[:5]}"


def test_hidelinks_present():
    """hyperref com hidelinks (R4 Claim 16): a ausencia reintroduz caixas de link."""
    assert "hidelinks" in MAIN_TEX.read_text(), \
        "hidelinks option absent from hyperref in main.tex"


def test_monotonicity_sign_law_not_negated():
    """O erro R4 era a lei enunciada como sign(eta') = -sign(mu). Falha se qualquer
    vizinhanca de eta_j' exibir o padrao negado '... = -sign(mu...)'."""
    negated = re.compile(
        r"=\s*-\s*(?:\\,)?\(?\\(?:mathrm|operatorname)\{sign\}")
    lines = _manuscript_text().splitlines()
    offenders = []
    for i, line in enumerate(lines):
        if "eta_j'" not in line.replace(" ", ""):
            continue
        window = "\n".join(lines[max(0, i - 2): i + 3])
        if negated.search(window):
            offenders.append(f"line {i + 1}: {line.strip()}")
    assert not offenders, f"negated sign-law pattern near eta_j': {offenders}"


# ---------------------------------------------------------------------------
# (d) R6 manuscript grep gates (E13-D1)
# ---------------------------------------------------------------------------

def test_no_r6_banned_phrases():
    """R6: o reposicionamento substituiu estas formulas por enunciados formais;
    o gate impede regressao (plan R6, D1)."""
    banned = re.compile(
        r"lies in the denominator|earns its keep|never present this|named and managed",
        re.IGNORECASE)
    hits = [f"{i}: {line.strip()}"
            for i, line in enumerate(_manuscript_text().splitlines(), 1)
            if banned.search(line)]
    assert not hits, f"R6-banned phrasing found in manuscript: {hits[:5]}"


def test_abstract_contains_dr_qualifier():
    """R6 (reviewer item 5): o abstract deve carregar a limitacao DR verbatim —
    a robustificacao acontece dentro de uma banda likelihood-ratio."""
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}",
                  MAIN_TEX.read_text(), re.S)
    assert m, "abstract not found"
    flat = re.sub(r"\s+", " ", m.group(1))
    assert "likelihood-ratio band" in flat, \
        "abstract missing the 'likelihood-ratio band' DR qualifier"


# ---------------------------------------------------------------------------
# (e) R7 manuscript grep gates (E14-P11)
# ---------------------------------------------------------------------------

def test_no_r7_banned_phrases():
    """R7: a identidade foi reconstruida em torno do teorema de convexidade; o
    enquadramento 'narrow' e a forma DRO nao-qualificada nao podem regressar."""
    banned = re.compile(
        r"contribution of the present paper is narrow"
        r"|extends distributionally robustly",
        re.IGNORECASE)
    hits = [f"{i}: {line.strip()}"
            for i, line in enumerate(_manuscript_text().splitlines(), 1)
            if banned.search(line)]
    assert not hits, f"R7-banned phrasing found in manuscript: {hits[:5]}"


def test_abstract_contains_hyphenated_band_variant():
    """R7 (reviewer 4.6): o abstract nomeia a variante DR como
    'likelihood-ratio-band distributionally robust variant'."""
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}",
                  MAIN_TEX.read_text(), re.S)
    assert m, "abstract not found"
    flat = re.sub(r"\s+", " ", m.group(1))
    assert "likelihood-ratio-band" in flat, \
        "abstract missing the hyphenated 'likelihood-ratio-band' DR variant naming"
