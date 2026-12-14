"""Generate both manuscript tables and check the occupancy quantiles from holding times."""

import csv
import gzip
import math
from collections import defaultdict
from pathlib import Path
from statistics import mean, stdev
import numpy as np
from scipy.stats import t

ROOT = Path(__file__).resolve().parents[1]


def mean_se(values):
    return f"{mean(values):.1f} $\\pm$ {stdev(values) / math.sqrt(len(values)):.1f}"


def read(name):
    with (ROOT / "data" / name).open() as source:
        return list(csv.DictReader(source))


def verify_occupancy(summary_name, histogram_name):
    by_run = defaultdict(list)

    def key(row):
        return tuple(float(row[k]) for k in ("lambda", "mu", "U", "replicate"))

    with gzip.open(ROOT / "data" / histogram_name, "rt") as source:
        for row in csv.DictReader(source):
            by_run[key(row)].append((int(row["N"]), float(row["duration"])))
    summaries = read(summary_name)
    assert set(by_run) == {key(r) for r in summaries} and len(by_run) == len(summaries)
    for row in summaries:
        entries = sorted(by_run[key(row)])
        total = math.fsum(t for _, t in entries)
        assert all(t >= 0 for _, t in entries) and math.isclose(
            total, 18000, rel_tol=1e-12
        )
        assert math.isclose(
            math.fsum(n * t for n, t in entries) / total,
            float(row["N_mean"]),
            rel_tol=1e-12,
        )
        durations = np.cumsum([t for _, t in entries])
        for q in [25, 50, 75, 90, 95, 99]:
            assert entries[np.searchsorted(durations, total * q / 100)][0] == int(
                row[f"N_q{q}"]
            )
    print(f"{len(summaries)} observation windows verified from {histogram_name}")


def write_rows(name, rows):
    (ROOT / "verification" / name).write_text(
        "".join(" & ".join(r) + r" \\" + "\n" for r in rows) + r"\hline" + "\n"
    )


if __name__ == "__main__":
    recovery = read("recovery_runs.csv")
    assert len(recovery) == 1600 and all(r["completed"] == "True" for r in recovery)
    rows = []
    diagnostics = []
    for mu in [1, 5]:
        for initial in ["pure", "background"]:
            fields = ["Pure" if initial == "pure" else "With background", str(mu)]
            for m in [2, 3]:
                sizes = [1000 * 4**j for j in range(5)]
                groups = [
                    [
                        float(r["peak_time"])
                        for r in recovery
                        if int(r["m"]) == m
                        and float(r["mu"]) == mu
                        and r["initialization"] == initial
                        and int(r["N0"]) == n
                    ]
                    for n in sizes
                ]
                assert all(len(g) == 40 for g in groups)
                means = np.array([mean(g) for g in groups])
                weights = (
                    means / np.array([stdev(g) / len(g) ** 0.5 for g in groups])
                ) ** 2
                X = np.column_stack((np.log(sizes), np.ones(5)))
                cov = np.linalg.inv(X.T @ (weights[:, None] * X))
                coef = cov @ (X.T @ (weights * np.log(means)))
                residuals = np.log(means) - X @ coef
                se = (cov[0, 0] * max(1, sum(weights * residuals**2) / 3)) ** 0.5
                logged = np.log(means)
                rss = sum(weights * residuals**2)
                r_squared = 1 - rss / sum(
                    weights * (logged - np.average(logged, weights=weights)) ** 2
                )
                alternatives = []
                for shape in [np.sqrt(sizes), np.sqrt(sizes) * np.log(sizes)]:
                    difference = logged - np.log(shape)
                    alternatives.append(
                        sum(
                            weights
                            * (difference - np.average(difference, weights=weights))
                            ** 2
                        )
                    )
                diagnostics.append(
                    [mu, initial, m, coef[0], se, r_squared, rss, *alternatives]
                )
                fields.append(rf"${coef[0]:.2f}\pm{se:.2f}$")
            rows.append(fields)
    write_rows("recovery-rows.tex", rows)
    with (ROOT / "verification/recovery-fits.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            [
                "mu",
                "initialization",
                "chunks",
                "slope",
                "slope_se",
                "weighted_R2",
                "power_RSS",
                "sqrt_RSS",
                "sqrt_log_RSS",
            ]
        )
        writer.writerows(diagnostics)
    occupancy = read("variant_occupancy.csv")
    peaks = read("variant_recovery.csv")
    rows = []
    for seed in ["random", "local", "global"]:
        for count in ["exclude", "include"]:

            def match(r):
                return (
                    r["count_rule"] == count
                    and r["seed_policy"] == seed
                    and float(r["mu"]) == 5
                )

            obs = [float(r["N_mean"]) for r in occupancy if match(r)]
            rec = [
                float(r["peak_time"])
                for r in peaks
                if match(r) and int(r["N0"]) == 64000 and r["escaped"] == "True"
            ]
            assert len(obs) == 3 and len(rec) == 20
            rows.append(
                [
                    seed.title(),
                    "out" if count == "exclude" else "in",
                    f"{min(obs):.1f}--{max(obs):.1f}",
                    mean_se(rec),
                ]
            )
    write_rows("variant-rows.tex", rows)
    verify_occupancy("occupancy_quantiles.csv", "residence_times.csv.gz")

    verify_occupancy("additional/quantiles.csv", "additional/residence.csv.gz")
    comparison = read("policy_comparison.csv")
    data = []
    for policy, label in [
        ("reference", "Random-useful seed"),
        ("global_ms", "Global MS"),
        ("hybrid_seed", "Hybrid seed"),
    ]:
        group = [r for r in comparison if r["policy"] == policy]
        assert len(group) == 20 and len({r["rng_seed"] for r in group}) == 20
        data.append(
            [
                label,
                *[
                    mean_se([float(r[k]) for r in group])
                    for k in ["peak_time", "overshoot"]
                ],
            ]
        )
    write_rows("policy-rows.tex", data)

    runs = read("matched_swarm.csv")
    assert len(runs) == 450
    measurements = defaultdict(dict)
    arrival_totals = {}
    for row in runs:
        rep = int(row["rep"])
        key = row["policy"], int(row["m"]), float(row["gamma"])
        assert rep not in measurements[key]
        assert int(row["arrival_seed"]) == 480000 + rep
        assert int(row["contact_seed"]) == 590000 + rep
        arrivals = int(row["arrivals"])
        assert arrival_totals.setdefault(rep, arrivals) == arrivals
        assert arrivals - int(row["departures"]) == int(row["final_n"])
        value = float(row["mean_n"])
        assert 0 <= value <= arrivals
        measurements[key][rep] = value
    assert all(set(group) == set(range(10)) for group in measurements.values())
    labels = {
        "Local": "Local/out",
        "Reference": "Reference",
        "EmptyFirst": "Empty-first",
        "Latest": "Latest-ID",
        "MS": "MS ($2k$)",
    }
    ours = ["Local", "Reference", "EmptyFirst", "Latest"]
    baselines = ["RC", "CC", "MS", "GS", "RF", "RFwPMS"]
    all_rules = ours + baselines
    best_by_pieces = {
        pieces: min(round(mean(measurements[r, pieces, 0].values())) for r in all_rules)
        for pieces in [3, 5, 10, 50]
    }

    def format_group(rules):
        lines = []
        for rule in rules:
            cells = [labels.get(rule, rule)]
            for pieces in [3, 5, 10, 50]:
                values = measurements[rule, pieces, 0].values()
                avg = mean(values)
                text = f"{avg:.0f} ({stdev(values)/math.sqrt(10):.1f})"
                if round(avg) == best_by_pieces[pieces]:
                    text = rf"\textbf{{{text}}}"
                cells.append(text)
            lines.append(" & ".join(cells) + r" \\" + "\n")
        return "".join(lines)

    matched_tex = (
        format_group(ours)
        + r"\hline" + "\n"
        + r"\multicolumn{5}{@{}l}{\emph{Literature baselines}} \\" + "\n"
        + format_group(baselines)
        + r"\hline" + "\n"
    )
    (ROOT / "verification" / "matched-rows.tex").write_text(matched_tex)
    hybrid = [measurements["Hybrid", 3, g] for g in [.01,.05,.10,.25,.50]]
    local = measurements["Local", 3, 0]
    differences = [hybrid[2][i] - local[i] for i in range(10)]
    radius = 2.262157 * stdev(differences) / math.sqrt(10)
    macros = {
        "hybridMeans": ", ".join(f"{mean(group.values()):.1f}" for group in hybrid),
        "localMean": f"{mean(local.values()):.1f}",
        "pairedRange": f"[{mean(differences)-radius:.1f},{mean(differences)+radius:.1f}]",
    }
    paired = defaultdict(dict)
    arrival_counts = {}
    for row in read("priority_occupancy.csv") + read("local_occupancy.csv"):
        policy, rep = row["policy"], int(row["rep"])
        assert rep not in paired[policy]
        assert int(row["arrival_seed"]) == 36000000+rep and int(row["contact_seed"]) == 37000000+rep
        arrivals = int(row["arrivals"])
        assert arrival_counts.setdefault(rep, arrivals) == arrivals
        assert arrivals-int(row["departures"]) == int(row["final_n"])
        assert math.isclose(float(row["mean_n"]), mean(float(row[f"block{i}"]) for i in range(1,5)), rel_tol=1e-10)
        paired[policy][rep] = row
    policies = ["Reference", "EmptyFirst", "Latest"]
    assert set(paired) == set(policies + ["Local"])
    assert all(set(paired[p]) == set(range(20)) for p in paired)
    for metric, macro in [("mean_n","longMeans"), ("q95","longQuantiles")]:
        values = [mean(float(paired[p][i][metric]) for i in range(20)) for p in policies]
        macros[macro] = ", ".join(f"{v:.1f}" for v in values)
    for p, macro in [("Latest","latestContrast"), ("EmptyFirst","emptyContrast")]:
        diff = [float(paired["Reference"][i]["mean_n"])-float(paired[p][i]["mean_n"]) for i in range(20)]
        mid = mean(diff)
        radius = t.ppf(.9875,19)*stdev(diff)/math.sqrt(20)
        macros[macro] = f"{mid:.1f} [{mid-radius:.1f}, {mid+radius:.1f}]"
    local_means = [float(paired["Local"][i]["mean_n"]) for i in range(20)]
    reductions = sorted(float(paired["Reference"][i]["mean_n"]) - value
                        for i, value in enumerate(local_means))
    # The sixth and fifteenth order statistics cover the median with
    # probability at least 1 - 2 P(Binomial(20, 1/2) <= 5).
    macros["localLongMean"] = f"{mean(local_means):.1f}"
    macros["localMedianReduction"] = f"{np.median(reductions):.1f}"
    macros["localMedianBounds"] = f"{reductions[5]:.1f}--{reductions[14]:.1f}"
    (ROOT / "verification/matched-values.tex").write_text(
        "".join(r"\newcommand{\%s}{%s}" % item + "\n" for item in macros.items())
    )
