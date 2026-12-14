"""Paired window contrasts and exposure-weighted cohort summaries for the carrier study."""
import csv
import math
from collections import defaultdict
from pathlib import Path
from statistics import mean, stdev

from scipy.stats import t

ROOT = Path(__file__).resolve().parents[1]
summary, contrasts = [], []
for filename, reps, windows in [
    ("piece_loss", range(20), {100:300, 2000:22000, 22000:42000}),
    ("coverage_holdout", range(100,200), {100:300}),
]:
    groups = defaultdict(dict)
    arrivals, cohorts = {}, {}
    with (ROOT / "data" / f"{filename}.csv").open() as source:
        for line in csv.DictReader(source):
            rule = line.pop("rule")
            r = {key:float(value) for key,value in line.items()}
            k, start, rep = int(r["k"]), int(r["left"]), int(r["rep"])
            assert r["right"] == windows[start] and rep in reps
            assert arrivals.setdefault(rep,r["arrivals"]) == r["arrivals"]
            assert cohorts.setdefault((rep,start),r["peers"]) == r["peers"]
            assert 0 <= r["old"] <= r["peers"] and 0 <= r["departures"] <= r["arrivals"]
            assert 0 <= r["gap_time"] <= r["right"]-start+1e-7
            assert 0 <= r["gap_area"] <= r["area"]+1e-7 and 0 <= r["unseen_area"] <= r["area"]+1e-7
            assert 0 <= r["excess_wait"] <= 80*r["old"]+1e-6 and 0 <= r["gap_wait"] <= 100*r["losses"]+1e-6
            group = groups[k,start,rule]
            assert rep not in group
            group[rep] = r
    def rules(k):
        if filename=="coverage_holdout": return ["Reference","Latest","BeforeCoverage","AfterCoverage"]
        return ["Reference","Latest","GapOnly","OutsideOnly"] if k==3 else ["Reference","Latest"]
    sizes = [50] if filename=="coverage_holdout" else [3,10,50]
    assert set(groups)=={(k,start,rule) for k in sizes for start in windows for rule in rules(k)}
    for (k,start,rule), group in sorted(groups.items()):
        assert set(group)==set(reps)
        total = {key:sum(r[key] for r in group.values()) for key in next(iter(group.values()))}
        span=windows[start]-start
        occ=total["area"]/(len(reps)*span)
        def ratio(num,den):
            return total[num]/total[den] if total[den] else ""
        summary.append([filename,k,start,windows[start],rule,len(reps),occ,ratio("gap_area","area"),
                        ratio("unseen_area","area"),total["gap_time"]/(len(reps)*span),int(total["losses"]),
                        ratio("gap_wait","losses"),ratio("old","peers"),ratio("excess_wait","old")])
        if rule=="Reference": continue
        control=groups[k,start,"Reference"]
        diff=[(group[i]["area"]-control[i]["area"])/span for i in reps]
        # Nine k-by-window contrasts; six exploratory gap-switch contrasts; three holdout contrasts.
        family=3 if filename=="coverage_holdout" else (9 if rule=="Latest" else 6)
        radius=t.ppf(1-.025/family,len(diff)-1)*stdev(diff)/math.sqrt(len(diff))
        center=mean(diff)
        contrasts.append([filename,k,start,windows[start],rule,len(diff),family,center,center-radius,center+radius])
    if filename=="piece_loss":
        with (ROOT/"data/matched_swarm.csv").open() as f:
            for r in csv.DictReader(f):
                k,rep,rule=int(r["m"]),int(r["rep"]),r["policy"]
                if k in sizes and rule in ("Latest","Reference"):
                    assert math.isclose(float(r["mean_n"]),groups[k,100,rule][rep]["area"]/200,rel_tol=1e-9)

for name,header,rows in [
    ("piece-loss-summary","design,k,left,right,rule,runs,mean_n,gap_area_share,unseen_area_share,gap_time_share,eligible_losses,capped_gap_mean,frac_over20,capped_excess_if_over20",summary),
    ("piece-loss-contrasts","design,k,left,right,rule,runs,bonferroni_count,paired_difference,low95,high95",contrasts),
]:
    with (ROOT/"verification"/f"{name}.csv").open("w",newline="") as dest:
        w=csv.writer(dest,lineterminator="\n"); w.writerow(header.split(",")); w.writerows(rows)
