"""Public hourly data for the microgrid study: NASA POWER -> capacity factors (CF).

Everything here was fixed before any robustness score was computed on the data (the rule is
restated in case_microgrid_sites.py). One row per site: the 48 contiguous US state capitals,
grouped by Census division. ``fetch`` needs the network; the committed
``data/microgrid_cf.npz`` (CFs in the two windows only, 1e-4 resolution) does not.

Source: NASA Langley Research Center POWER Project, hourly point API, community RE,
parameters ALLSKY_SFC_SW_DWN (Wh/m2), T2M (C), WS50M (m/s), local solar time.

Run: python experiments/microgrid_data.py        (downloads ~48 x 6 years, ~3 min)
"""

from __future__ import annotations

import io
import sys
import time
import urllib.request
from pathlib import Path
from typing import Dict, Tuple

import numpy as np

OUT = Path(__file__).resolve().parent / "data" / "microgrid_cf.npz"
YEARS = (2018, 2023)
WINDOWS = {"summer_afternoon": ((6, 7, 8), (14, 15, 16, 17)),
           "winter_evening": ((12, 1, 2), (17, 18, 19, 20))}

# state: (capital, lat, lon, Census division)
SITES: Dict[str, Tuple[str, float, float, str]] = {
    "ME": ("Augusta", 44.31, -69.78, "New England"), "NH": ("Concord", 43.21, -71.54, "New England"),
    "VT": ("Montpelier", 44.26, -72.58, "New England"), "MA": ("Boston", 42.36, -71.06, "New England"),
    "RI": ("Providence", 41.82, -71.41, "New England"), "CT": ("Hartford", 41.76, -72.68, "New England"),
    "NY": ("Albany", 42.65, -73.76, "Middle Atlantic"), "NJ": ("Trenton", 40.22, -74.76, "Middle Atlantic"),
    "PA": ("Harrisburg", 40.27, -76.88, "Middle Atlantic"),
    "OH": ("Columbus", 39.96, -83.00, "East North Central"), "IN": ("Indianapolis", 39.77, -86.16, "East North Central"),
    "IL": ("Springfield", 39.80, -89.65, "East North Central"), "MI": ("Lansing", 42.73, -84.56, "East North Central"),
    "WI": ("Madison", 43.07, -89.40, "East North Central"),
    "MN": ("Saint Paul", 44.95, -93.09, "West North Central"), "IA": ("Des Moines", 41.59, -93.60, "West North Central"),
    "MO": ("Jefferson City", 38.58, -92.17, "West North Central"), "ND": ("Bismarck", 46.81, -100.78, "West North Central"),
    "SD": ("Pierre", 44.37, -100.35, "West North Central"), "NE": ("Lincoln", 40.81, -96.70, "West North Central"),
    "KS": ("Topeka", 39.05, -95.68, "West North Central"),
    "DE": ("Dover", 39.16, -75.52, "South Atlantic"), "MD": ("Annapolis", 38.98, -76.49, "South Atlantic"),
    "VA": ("Richmond", 37.54, -77.44, "South Atlantic"), "WV": ("Charleston", 38.35, -81.63, "South Atlantic"),
    "NC": ("Raleigh", 35.78, -78.64, "South Atlantic"), "SC": ("Columbia", 34.00, -81.03, "South Atlantic"),
    "GA": ("Atlanta", 33.75, -84.39, "South Atlantic"), "FL": ("Tallahassee", 30.44, -84.28, "South Atlantic"),
    "KY": ("Frankfort", 38.20, -84.87, "East South Central"), "TN": ("Nashville", 36.16, -86.78, "East South Central"),
    "AL": ("Montgomery", 32.38, -86.31, "East South Central"), "MS": ("Jackson", 32.30, -90.18, "East South Central"),
    "AR": ("Little Rock", 34.75, -92.29, "West South Central"), "LA": ("Baton Rouge", 30.45, -91.19, "West South Central"),
    "OK": ("Oklahoma City", 35.47, -97.52, "West South Central"), "TX": ("Austin", 30.27, -97.74, "West South Central"),
    "MT": ("Helena", 46.59, -112.04, "Mountain"), "ID": ("Boise", 43.62, -116.20, "Mountain"),
    "WY": ("Cheyenne", 41.14, -104.82, "Mountain"), "CO": ("Denver", 39.74, -104.99, "Mountain"),
    "NM": ("Santa Fe", 35.69, -105.94, "Mountain"), "AZ": ("Phoenix", 33.45, -112.07, "Mountain"),
    "UT": ("Salt Lake City", 40.76, -111.89, "Mountain"), "NV": ("Carson City", 39.16, -119.77, "Mountain"),
    "WA": ("Olympia", 47.04, -122.90, "Pacific"), "OR": ("Salem", 44.94, -123.04, "Pacific"),
    "CA": ("Sacramento", 38.58, -121.49, "Pacific"),
}


def solar_cf(ghi: np.ndarray, t_air: np.ndarray) -> np.ndarray:
    """PVWatts-style: 1000 W/m2 reference, -0.4 %/C on cell temperature, 14 % system losses."""
    t_cell = t_air + 0.03 * ghi
    return np.clip(ghi / 1000.0 * (1.0 - 0.004 * (t_cell - 25.0)) * 0.86, 0.0, 1.0)


def wind_cf(v: np.ndarray) -> np.ndarray:
    """Generic turbine: cut-in 3, rated 12, cut-out 25 m/s, cubic in between."""
    return np.where((v < 3.0) | (v > 25.0), 0.0, np.clip((v**3 - 27.0) / (12.0**3 - 27.0), 0.0, 1.0))


def _download(lat: float, lon: float) -> np.ndarray:
    url = ("https://power.larc.nasa.gov/api/temporal/hourly/point?parameters="
           "ALLSKY_SFC_SW_DWN,T2M,WS50M&community=RE"
           f"&longitude={lon}&latitude={lat}&start={YEARS[0]}0101&end={YEARS[1]}1231"
           "&format=CSV&time-standard=LST")
    for attempt in range(4):
        try:
            text = urllib.request.urlopen(url, timeout=120).read().decode().replace("\r\n", "\n")
            break
        except Exception:
            if attempt == 3:
                raise
            time.sleep(5 * (attempt + 1))
    head, body = text.split("-END HEADER-\n")
    assert body.startswith("YEAR,MO,DY,HR,ALLSKY_SFC_SW_DWN,T2M,WS50M"), body[:80]
    return np.loadtxt(io.StringIO(body), delimiter=",", skiprows=1)


def fetch() -> None:
    out = {}
    for st, (_, lat, lon, _) in SITES.items():
        d = _download(lat, lon)
        ok = (d[:, 4:] > -900).all(axis=1)             # -999 = missing
        for w, (months, hours) in WINDOWS.items():
            sel = ok & np.isin(d[:, 1], months) & np.isin(d[:, 3], hours)
            cf = np.column_stack([solar_cf(d[sel, 4], d[sel, 5]), wind_cf(d[sel, 6])])
            out[f"{st}|{w}|cf"] = np.round(cf * 1e4).astype(np.uint16)
            out[f"{st}|{w}|year"] = d[sel, 0].astype(np.uint16)
        print(st, int((~ok).sum()), "missing", len(d), "hours", flush=True)
    np.savez_compressed(OUT, **out)


def load() -> Dict[str, Dict[str, Tuple[np.ndarray, np.ndarray]]]:
    """site -> window -> (years (N,), CF (N, 2) = [solar, wind])."""
    z = np.load(OUT)
    return {st: {w: (z[f"{st}|{w}|year"].astype(int), z[f"{st}|{w}|cf"] / 1e4) for w in WINDOWS}
            for st in SITES}


if __name__ == "__main__":
    sys.exit(fetch())
