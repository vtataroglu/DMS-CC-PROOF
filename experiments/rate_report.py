"""Summarize independent replicates and verify the manuscript contrasts."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import fmean, stdev
from math import sqrt
from scipy.stats import t

ROOT = Path(__file__).resolve().parents[1]

def rows(name):
    with (ROOT / "data" / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))

def estimate(values, alpha=.05):
    mean = fmean(values)
    radius = t.ppf(1-alpha/2,len(values)-1)*stdev(values)/sqrt(len(values))
    return (mean, mean-radius, mean+radius)

groups = defaultdict(list)
for design, expected in [('grid',224),('long',8),('corner_long',20),('club',64)]:
    data = rows('rate_'+design)
    assert len(data)==expected and len({r['seed'] for r in data})==expected
    for r in data:
        groups[design,int(r['lambda']),float(r['mu']),int(r['initial_n'])].append(r)

with (ROOT/'verification/rate-summary.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['design','lambda','mu','initial_n','metric','estimate','low95','high95'])
    for key, sample in sorted(groups.items()):
        design=key[0]
        assert {int(r['rep']) for r in sample}==set(range({'club':16,'corner_long':20}.get(design,8)))
        def report(metric, values):
            w.writerow([*key,metric,*estimate(list(values))])
        report('occupancy',(fmean(float(r['block'+str(b)]) for b in range(1,5)) for r in sample))
        if design=='grid':
            assert all(r['cohort']==r['departed_cohort'] and int(r['cohort'])>0 for r in sample)
            report('mean_sojourn',(float(r['departed_sojourn_sum'])/int(r['cohort']) for r in sample))
            for field in ['null_calls','profiles']:
                report(field+'_per_peer_call',(int(r[field])/int(r['peer_calls']) for r in sample))
        elif design=='club':
            report('one_unit_change',(int(r['final_n'])-key[3] for r in sample))
        else:
            expected_end = 42000 if design=='corner_long' else 1000000
            assert all(float(r['end'])==expected_end for r in sample)
            for b in range(1,5): report('block'+str(b),(float(r['block'+str(b)]) for r in sample))
            report('last_minus_first',(float(r['block4'])-float(r['block1']) for r in sample))

peak={p:{int(r['rng_seed']):float(r['peak_time']) for r in rows('policy_comparison') if r['policy']==p}
      for p in ['reference','global_ms','hybrid_seed']}
a,b=peak['reference'],peak['hybrid_seed']
assert a.keys()==b.keys() and len(a)==20
diff=[a[k]-b[k] for k in a]
print('Reference minus hybrid, single contrast and three-pair Bonferroni:',estimate(diff),estimate(diff,.05/3))
for seed in ['random','global']:
    values=[float(r['peak_time']) for r in rows('variant_recovery') if r['seed_policy']==seed
            and r['count_rule']=='include' and int(r['N0'])==64000 and float(r['mu'])==5]
    assert len(values)==20
    print(seed,'in: unrounded SE',stdev(values)/sqrt(len(values)))
