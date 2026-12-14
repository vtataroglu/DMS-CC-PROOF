"""Compare the coverage-controlled startup experiment and long-run observation blocks."""

import csv
import numpy as np
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "font.size": 8,
    "axes.labelsize": 8,
    "axes.titlesize": 8,
    "xtick.labelsize": 7,
    "ytick.labelsize": 7,
    "legend.fontsize": 6.5,
})

here = Path(__file__).resolve().parent
with (here.parent / "data/coverage_holdout.csv").open() as stream:
    holdout = list(csv.DictReader(stream))
fig, (ax, trace) = plt.subplots(2, 1, figsize=(3.9, 3.65), layout="constrained")
# Paired contrasts share the same 100 independent arrival streams.
from scipy.stats import t
cells = {r: {} for r in ("Reference", "Latest", "BeforeCoverage", "AfterCoverage")}
for row in holdout:
    cells[row["rule"]][int(row["rep"])] = float(row["area"])/200
for x, policy in enumerate(("Latest", "BeforeCoverage", "AfterCoverage")):
    d = np.array([cells[policy][i]-cells["Reference"][i] for i in range(100,200)])
    margin = t.ppf(1-.025/3,99)*d.std(ddof=1)/10
    ax.errorbar(x, d.mean(), yerr=margin, fmt="o", ms=3.8, elinewidth=1.0, capsize=2.8, capthick=1.0, color="#295178")
ax.axhline(0, color=".5", lw=.7)
ax.set(xlim=(-.5,2.5), xticks=[0,1,2], xticklabels=["Always","Before","After"],
       xlabel="Latest-ID relative to first coverage", ylabel="Excess peers")
ax.grid(axis="y",alpha=.22)
# The independent replicate is the sampling unit; each block spans 10,000 time units.
with (here.parent / "data/priority_occupancy.csv").open() as stream:
    long_runs = list(csv.DictReader(stream))
with (here.parent / "data/local_occupancy.csv").open() as stream:
    long_runs.extend(csv.DictReader(stream))
for policy, label, marker, offset, color in [
    ("Local", "Local/out", "s", .13, "#5e3980"),
    ("Reference", "Random", "o", -.08, "#295178"),
    ("EmptyFirst", "Empty-first", "^", 0, "#357654"),
    ("Latest", "Latest-ID", "x", .08, "#943d20"),
]:
    sample = [r for r in long_runs if r["policy"] == policy]
    assert len(sample) == 20
    blocks = np.array([[float(r[f"block{b}"]) for b in range(1,5)] for r in sample])
    trace.plot(np.arange(1,5)+offset, blocks.mean(axis=0), marker=marker, color=color,
               label=label, lw=1, ms=4)
trace.set(yscale="log", xticks=[1,2,3,4], xlabel="Observation block (10,000 time units)",
          ylabel="Mean peers", ylim=(16, 5000))
trace.legend(fontsize=6.5, loc="upper center", ncol=2, frameon=False, handlelength=1)
trace.grid(axis="y",alpha=.2)
fig.savefig(here / "occupancy.pdf", metadata={"CreationDate": None, "ModDate": None})
