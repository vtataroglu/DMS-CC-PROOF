"""Rollout completions by ten mean seed-contact intervals, paired by arrival stream."""
import csv
from pathlib import Path
from statistics import mean, stdev

from scipy.stats import t

with Path(__file__).with_name("deadline.csv").open() as source:
    observations = list(csv.DictReader(source))
assert len(observations) == 1600
for arrival, contact in [(5, 1), (20, 5)]:
    pairs = {}
    for row in observations:
        if (int(row["lambda"]), int(row["mu"])) != (arrival, contact):
            continue
        pair = pairs.setdefault(int(row["rep"]), {})
        arm = row["arm"]
        assert arm in ("finish", "stay") and arm not in pair
        pair[arm] = int(row["completed_by_10"])
        assert 0 <= pair[arm] <= 100
    assert set(pairs) == set(range(400, 800))
    differences = [pair["stay"] - pair["finish"] for pair in pairs.values()]
    gain = mean(differences)
    # Two two-sided comparisons, with familywise alpha 0.05.
    margin = t.ppf(1 - 0.05 / 4, len(pairs) - 1) * stdev(differences) / len(pairs)**0.5
    arms = [mean(pair[arm] for pair in pairs.values()) for arm in ("finish", "stay")]
    print(f"lambda={arrival}, mu={contact}: {arms[0]:.1f}, {arms[1]:.1f}; "
          f"paired gain {gain:.1f} [{gain-margin:.1f}, {gain+margin:.1f}]")
