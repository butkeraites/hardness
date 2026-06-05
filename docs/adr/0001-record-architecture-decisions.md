# 1. Record architecture decisions

- **Status:** Accepted
- **Date:** 2026-06-05
- **Deciders:** Butkeraites, Salles Neto, Lodwick
- **Backlog:** E0-S02

## Context

The hardness program (see `docs/Study_of_hardness/PAPER_PLAN.md` and `BACKLOG.md`) makes choices a
referee or a future contributor will need to understand and trust: the Agda foundation, the integration
model, the sampling design, the baseline reimplementations. The project's organizing principle is that
**every claim is backed by an inspectable artifact**. Decisions are claims too, so they need an artifact.

## Decision

We keep a log of Architecture Decision Records (ADRs), one Markdown file per decision, in `docs/adr/`,
numbered sequentially. We use the lightweight Nygard format (Context / Decision / Consequences). Each
epic opens at least one ADR for its load-bearing choice. ADRs are immutable once Accepted; a later ADR
that reverses an earlier one references it and flips the earlier one's status to *Superseded*.

`template.md` in this directory is the starting point for new ADRs.

## Consequences

- The "why" behind each choice is traceable from the paper's reproducibility appendix (E1-S09) and the
  traceability matrix (E0-S04).
- A small per-decision overhead; offset by not re-litigating settled choices.
- ADR numbers become stable references usable in commit messages, PRs, and backlog notes.
