"""Plot first-carrier times and check the finite-window seed comparison."""
import csv
from math import isclose, sqrt
from pathlib import Path
from statistics import mean, median, stdev

import matplotlib.pyplot as plt
from scipy.stats import binom, t, ttest_ind

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
SIZES = (250, 1000, 4000)
plt.rcParams.update({
    "pdf.fonttype": 42,
    "font.size": 8,
    "axes.labelsize": 8,
    "axes.titlesize": 8,
    "xtick.labelsize": 7,
    "ytick.labelsize": 7,
    "legend.fontsize": 6.5,
})


def read_runs(filename):
    with (DATA / filename).open(newline="") as f:
        rows = list(csv.DictReader(f))
    assert len({row["seed"] for row in rows}) == len(rows)
    return rows


def series(ax, rows, count, label, marker, color, offset, scaled_median):
    centers, lower, upper = [], [], []
    capped = {}
    for n in SIZES:
        group = [r for r in rows if int(r["initial"]) == n]
        assert len(group) == count and {int(r["rep"]) for r in group} == set(range(count))
        observations = []
        for row in group:
            horizon, event = float(row["horizon"]), float(row["first_carrier"])
            assert isclose(horizon, 10 * sqrt(n)) and (event == -1 or 0 <= event <= horizon)
            observations.append(float("inf") if event == -1 else event)
        capped[n] = [min(t, 10 * sqrt(n)) for t in observations]
        if scaled_median:
            ordered = sorted(ti / sqrt(n) for ti in observations)
            # Equal-tailed binomial order-statistic interval for the population median.
            i = int(binom.ppf(.025, count, .5))
            center, lo, hi = median(ordered), ordered[i], ordered[-1-i]
            assert hi < float("inf")
        else:
            center = mean(capped[n])
            margin = t.ppf(.975, count-1) * stdev(capped[n]) / sqrt(count)
            lo, hi = center - margin, center + margin
        centers.append(center)
        lower.append(center - lo)
        upper.append(hi - center)
    ax.errorbar([n * offset for n in SIZES], centers, yerr=[lower, upper],
                fmt=marker, label=label, color=color, capsize=2, ms=4, lw=1.1)
    return capped


fig, axes = plt.subplots(1, 2, figsize=(3.9, 2.5), layout="constrained")
original = read_runs("carrier_onset.csv")
comparison = read_runs("onset_seed_comparison.csv")
assert len(original) == 180 and len(comparison) == 768
assert not {r["seed"] for r in original}.intersection(r["seed"] for r in comparison)
for k, symbol, color, offset in [(3, "o", "#235d86", .84), (4, "s", "#ae521d", 1),
                                  (5, "^", "#39704d", 1.19)]:
    series(axes[0], [r for r in original if int(r["chunks"]) == k], 20,
           f"{k} pieces", symbol, color, offset, True)
estimates = {}
for rule, label, symbol, color, offset in [("Reference", "Random", "s", "#ae521d", .84),
                                           ("Local", "Local", "D", "#453774", .94),
                                           ("EmptyFirst", "Empty-first", "^", "#39704d", 1.05),
                                           ("Latest", "Latest-ID", "x", "#181818", 1.18)]:
    subset = [r for r in comparison if r["rule"] == rule and int(r["chunks"]) == 4]
    estimates[rule] = series(axes[1], subset, 64, label, symbol, color, offset, False)
axes[1].set(yscale="log", ylim=(1, 540))
axes[1].axhline(5.2, color="#39704d", ls=":", lw=0.9)
axes[1].set_ylabel("Mean capped time", fontsize=8)
for ax, title in zip(axes, ("Random-useful seed", "Four pieces")):
    ax.set(xscale="log", title=title)
    ax.set_xticks(SIZES, ["250", "1000", "4000"])
    ax.tick_params(labelsize=7)
    ax.title.set_fontsize(8)
    ax.legend(fontsize=6.5, loc="upper left" if ax is axes[1] else "upper right", frameon=False, ncol=1)
    ax.grid(axis="y", alpha=.2)
axes[0].set_ylim(0, 3.4)
axes[0].set_ylabel(r"Median $H_n/\sqrt{n}$", fontsize=8)
fig.supxlabel("Initial peers missing the same piece", fontsize=8)
fig.savefig(HERE / "recovery.pdf", metadata={"CreationDate": None, "ModDate": None})

random, local = (estimates[p][4000] for p in ("Reference", "Local"))
ci = ttest_ind(random, local, equal_var=False).confidence_interval()
print("At n=4000: restricted mean times and Welch 95% difference interval:",
      *(round(x, 2) for x in (mean(random), mean(local), mean(random)-mean(local), *ci)))
print("Empty-first means:", [mean(estimates["EmptyFirst"][n]) for n in SIZES])
print("Latest-ID means:", [mean(estimates["Latest"][n]) for n in SIZES])
print("Censored first arrivals by (initial, rule):",
      [(r["initial"], r["rule"]) for r in comparison if float(r["first_carrier"]) < 0])
