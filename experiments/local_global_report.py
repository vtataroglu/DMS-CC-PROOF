"""Matched arrival-stream comparisons of uncapped completion times."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import mean, stdev
from scipy.stats import t

root = Path(__file__).resolve().parents[1]
groups = defaultdict(dict)
with (root/"data/local_global.csv").open() as source:
    for row in csv.DictReader(source):
        key = int(row["k"]), int(row["lambda"]), int(row["mu"]), row["policy"]
        rep = int(row["rep"])
        assert rep not in groups[key] and int(row["cohort"]) > 0
        groups[key][rep] = row
assert len(groups) == 12
with (root/"verification/local-global.csv").open("w",newline="") as out:
    writer = csv.writer(out,lineterminator="\n")
    writer.writerow(["k","lambda","mu","policy","stream_mean","mean_within_stream_median",
                     "mean_within_stream_p95","mean_occupancy","paired_diff_vs_local","low95","high95"])
    for (k,lam,mu,policy), rows in sorted(groups.items()):
        local = groups[k,lam,mu,"Local"]
        assert set(rows) == set(range(100))
        assert all(row["cohort"] == local[i]["cohort"] for i,row in rows.items())
        diffs = [float(row["mean_wait"])-float(local[i]["mean_wait"]) for i,row in rows.items()]
        delta = mean(diffs)
        radius = stdev(diffs)*t.ppf(1-.025/8,99)/10
        stats = [mean(float(r[col]) for r in rows.values())
                 for col in ("mean_wait","median_wait","p95_wait","mean_n")]
        writer.writerow([k,lam,mu,policy,*stats,delta,delta-radius,delta+radius])
