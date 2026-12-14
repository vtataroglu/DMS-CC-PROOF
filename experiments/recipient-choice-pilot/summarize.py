"""Run-level paired differences in restricted mean time to completion."""
import sys
import csv
import random
from collections import defaultdict
from statistics import mean

cells = defaultdict(dict)
prefix = "followup-" if sys.argv[1:] == ["followup"] else ""
with open(prefix+"runs.csv") as source:
    for row in csv.DictReader(source):
        key = tuple(int(row[field]) for field in ("pieces", "lambda", "mu"))
        pair = cells[key].setdefault(int(row["rep"]), {})
        arm = int(row["arm"])
        assert arm not in pair
        pair[arm] = row
rng = random.Random(20261201)
assert len(cells) == 6
with open(prefix+"summary.csv", "w") as dest:
    out = csv.writer(dest)
    out.writerow(["pieces", "lambda", "mu", "arm", "baseline", "mean_wait", "delta", "lo95", "hi95","redirect_fraction"])
    for key, pairs in cells.items():
        assert len(pairs) == 60
        for p in pairs.values():
            assert set(p) == {0,1,2}
            for field in ("cohort","seed_events"):
                assert len({r[field] for r in p.values()}) == 1
        for arm, base in [(1,0),(2,0),(1,2)]:
            values = [float(p[arm]["mean_wait_capped"]) for p in pairs.values()]
            diffs = [v-float(p[base]["mean_wait_capped"]) for v,p in zip(values,pairs.values())]
            boot = sorted(sum(rng.choices(diffs,k=60))/60 for _ in range(10000))
            frac = sum(int(p[arm]["redirected"]) for p in pairs.values())/sum(int(p[arm]["seed_events"]) for p in pairs.values())
            out.writerow([*key,arm,base,*[round(x,5) for x in (mean(values),mean(diffs),boot[249],boot[9749],frac)]])
