"""Paired effects with simultaneous intervals over two settings per endpoint."""
from pathlib import Path
import csv
from statistics import mean, stdev
from math import sqrt
from scipy.stats import t

root = Path(__file__).resolve().parent
with (root/'runs.csv').open() as source:
    rows = list(csv.DictReader(source))
assert len(rows) == 1600
with (root/'summary.csv').open('w') as out:
    writer = csv.writer(out)
    writer.writerow(['lambda','mu','endpoint','pairs','finish','stay','finish_minus_stay','lower','upper'])
    for lam,mu in [(5,1),(20,5)]:
        subset = {(int(r['rep']),r['arm']):r for r in rows if (int(r['lambda']),int(r['mu']))==(lam,mu)}
        assert set(subset)=={(i,a) for i in range(400) for a in ('finish','stay')}
        for endpoint in ('total_wait','direct','lineage','lineage_to_cohort'):
            finish,stay = [[float(subset[i,a][endpoint]) for i in range(400)] for a in ('finish','stay')]
            diffs = [f-s for f,s in zip(finish,stay)]
            delta = mean(diffs)
            half = t.ppf(1-.05/4,399)*stdev(diffs)/sqrt(400)
            writer.writerow([lam,mu,endpoint,400,mean(finish),mean(stay),delta,delta-half,delta+half])
