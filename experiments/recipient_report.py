"""Paired comparisons against uniform recipients; caps are part of each estimand."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import mean, stdev
from scipy.stats import t

root = Path(__file__).resolve().parents[1]
groups = defaultdict(dict)
with (root / "data/recipient_memory.csv").open() as f:
    for row in csv.DictReader(f):
        key = int(row["k"]), float(row["lambda"]), row["start"], row["policy"]
        rep = int(row["rep"])
        assert rep not in groups[key]
        groups[key][rep] = row

def value(row):
    if row["start"] == "club":
        return float(row["capped_onset"])
    return float(row["capped_wait_sum"]) / int(row["cohort"])

assert len(groups) == 2*3*2*4
with (root / "verification/recipient-memory.csv").open("w", newline="") as out:
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["k","lambda","start","policy","runs","mean","diff_vs_random","low95","high95","censored"])
    for (k, rate, start, policy), rows in sorted(groups.items()):
        baseline = groups[k, rate, start, "Random"]
        assert set(rows) == set(range(30))
        paired = []
        for rep, row in rows.items():
            control = baseline[rep]
            assert row["cohort"] == control["cohort"]
            assert 0 <= value(row) <= (300 if start=="club" else 100)
            paired.append(value(row)-value(control))
        delta = mean(paired)
        # Simultaneous within each size/load/start comparison, three alternatives.
        radius = t.ppf(1-.025/3,29) * stdev(paired)/30**.5
        writer.writerow([k,rate,start,policy,30,mean(map(value,rows.values())),delta,
                         delta-radius,delta+radius,sum(int(r["censored"]) for r in rows.values())])
