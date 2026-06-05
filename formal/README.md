# `formal/` — Agda formalization of hardness

Machine-checked formalization of the hardness measure η and its analytical properties
(backlog **Epic E3**). The green `agda --safe` build of this library is the audit artifact for
the theory: every property the paper claims (§4) is intended to type-check here with no hidden
assumptions (see `POSTULATES.md`).

## Layout

| Path | Backlog | Purpose |
|---|---|---|
| `hardness-formal.agda-lib` | E3-S01 | Library config; depends on `standard-library`, builds with `--safe`. |
| `Everything.agda` | E3-S01 | Imports every module so one command type-checks the whole library. |
| `Smoke.agda` | E3-S01 | Toolchain smoke test — confirms Agda + stdlib build in CI. |
| `Reals/Interface.agda` | E3-S02/S03 | The *intended signature* of the reals + integral foundation, as tracked postulates. |
| `POSTULATES.md` | E3-S15 | Ledger of every postulate (assumption debt) and its discharge target. |

## Build locally

Requires Agda and `agda-stdlib` registered as `standard-library` (see versions pinned in
`.github/workflows/ci.yml` and `REPRODUCE.md`).

```sh
cd formal
agda --safe Everything.agda
```

A successful run prints nothing and exits 0. CI runs exactly this.

## Status

This is the **foundation scaffold** (E3-S01). The reals and integral are currently *postulated*
(`Reals/Interface.agda`) so downstream modules can be written against a stable interface while
the foundation decision in `docs/adr/0002-agda-reals-foundation.md` is executed. Discharging those
postulates is E3-S02 (reals/suprema) and E3-S03 (the integral — the highest-risk story).
