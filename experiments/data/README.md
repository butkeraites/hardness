# Data files: sources and terms

| File | What it holds | Source | Terms |
|---|---|---|---|
| `microgrid_cf.npz` | Solar and wind capacity factors for the 48 contiguous US state capitals, two daily windows, 2018-2023. Computed by `../microgrid_data.py`; it does not contain the raw NASA series. | NASA POWER, hourly point API, community RE, parameters `ALLSKY_SFC_SW_DWN`, `T2M`, `WS50M`, accessed 27 December 2026 | See below |
| `cvrp_smoke.json`, `cvrp_smoke_traveltime.json` | One small interval LP each (depot and 7 customers), built from instances A-n32-k05 and A-n33-k05 | [Set A](https://www.vrp-rep.org/datasets/item/2014-0000.html) of VRP-REP, which credits [P. Augerat (1995)](https://www.vrp-rep.org/references/item/augerat-1995.html) | VRP-REP calls itself an open-data platform; no licence text was found for the set |
| `pools/*/cvrp__*.jsonl.gz` | Candidate routes computed in this study, with solver status and times. Each candidate is the full solution vector: the arcs used, the load after each customer and, in the travel-time files, the arrival time at each customer. Customer demands and some travel times can be inferred from the solution vectors. The original benchmark files are not included; the instances are identified by name. | Solutions: this repository. Instances: VRP-REP | Repository licence for the solutions; for the instances, see the row above |
| `pools/*/grid_*.jsonl.gz` | Randomly generated interval LPs, with their candidate solutions | This repository | Repository licence |
| `manifest.json` | Hashes and parameters of 25 instances of `../generate.py`: 24 randomly generated ones and the farmer example. It does not contain the instances | This repository | Repository licence |

## NASA POWER

The data was obtained from National Aeronautics and Space Administration (NASA) Langley Research
Center's Prediction Of Worldwide Energy Resources (POWER) project funded through the NASA Earth
Science Division. The data was obtained from the POWER Project's Hourly version 2 service on
2026/12/27. The release number within version 2 was not recorded.

The [AWS Open Data registry entry](https://registry.opendata.aws/nasa-power/) for POWER states that
there are no restrictions on the use of the data, asks for a citation, and names
[Creative Commons BY 4.0](https://creativecommons.org/licenses/by/4.0/). The project's [referencing guide](https://power.larc.nasa.gov/docs/referencing/) gives the
wording above and also asks to be told of publications that use the data and of redistribution. The capacity
factors here are a modified product, and NASA does not endorse this work.
