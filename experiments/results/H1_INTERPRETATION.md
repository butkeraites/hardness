# H1 — Non-redundancy / divergence: interpretation

**Experiment:** `experiments/h1_divergence.py` · **Protocol:** `experiments/ANALYSIS_PLAN.md`
(statistical specification, revision R1) · **Data:** `h1_divergence.json` (CBC),
`h1_divergence_highs.json` (HiGHS). Decisions recomputed 2026-12-28 from the stored candidate pools.

## Headline

**Redundancy is rejected only against the radius of robust feasibility, not against brittleness.**
Rule in force: exact one-sided sign test over the 8 grid cells of H0 "median τ_b ≥ 0.95", Holm across
the six baselines at 5 %. 169 scored instances:

| η_weighted vs | median τ_b | 95 % CI (cells) | cells below 0.95 | p | redundancy rejected |
|---|---|---|---|---|---|
| brittleness | 0.845 | [0.784, 1.000] | 4 of 8 | 0.637 | no |
| NVDIC | cannot rank any pool | – | – | – | no |
| chance-ε | 0.816 | [0.796, 1.000] | 4 of 8 | 0.637 | no |
| bw-robustness | 0.609 | [0.581, 0.816] | 4 of 8 | 0.637 | no |
| RRF | 0.673 | [0.627, 0.754] | 8 of 8 | 0.004 | **yes** |
| weak/strong label | 0.529 | [0.491, 0.816] | 4 of 8 | 0.637 | no |

Same decisions at the thresholds 0.90 and 0.99, with HiGHS pools, and at every tolerance from 0 to 1e-4.

## Earlier criterion (record only)

The plan's original text asked for (a) a CI upper end below 0.95 and (b) different best solutions in
≥ 10 % of instances. By it H1 holds against no baseline: (b) is 0 % for all six. Earlier versions of this
note used that rule, or half of it.

## Why the best solution never differs from brittleness's

η = 1 and β = 0 hold on exactly the same candidates, the strongly feasible ones, and all 169 pools
contain at least one. That is a property of the protocol, not a finding about η.

## What the data do say

- **Exploratory, designed after seeing the result:** with strongly feasible candidates removed (120
  pools, 4 cells), the best solution differs from brittleness's in 13.3 % of pools and all four cell
  medians are below 0.95 (pooled 0.750). Four cells cannot reject at 5 % (smallest p = 0.0625). A
  hypothesis for a new plan.
- **Material reversals:** 66 % of instances (112 of 169) have a pair ordered oppositely by η and
  brittleness beyond the plan's margins (1 % of β's in-pool range, 0.01 in η). In the most pronounced
  one η's choice is violated less often (75 % vs 88 %) but its mean violation is *larger* (4.71 vs 3.50).
- **Validity:** median τ_b between η and the realized violation rate is 0.945 [0.928, 0.957] on the
  40-instance subset.
