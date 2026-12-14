"""Replay an archived recovery or policy-variant observation using its recorded seed."""

import argparse
import csv
from pathlib import Path
import numpy as np
import simulation
import variants

DATA = Path(__file__).resolve().parents[1] / "data"


def check(series, row):
    rng = int(row["rng_seed"])
    mu = float(row["mu"])
    if series == "variant_occupancy":
        model = variants.VModel(3, row["count_rule"], row["seed_policy"])
        trajectory, info = variants.simulate(
            model, 20, 1, mu, seed=rng, t_max=20000, max_eff=40_000_000, rec_every=50
        )
        times, pop = trajectory[:, 0], trajectory[:, 1]
        keep = times[:-1] > 2000
        weights = np.diff(times)[keep]
        avg = np.average(pop[:-1][keep], weights=weights)
        assert info["stop_reason"] == row["stop_reason"] and round(avg, 1) == float(
            row["N_mean"]
        )
        return
    size = int(row["N0"])
    chunks = int(row.get("m", 3))
    initial = {1 if chunks == 2 else 6: size}
    if row.get("initialization") == "background":
        if chunks == 2:
            initial[0] = round((20 * size**2 / (3 * mu)) ** (1 / 3))
        else:
            initial.update(
                dict.fromkeys((0, 2, 4), round(np.sqrt(20 * size / (6 * mu))))
            )
    start = sum(initial.values())
    peak = start
    first = 0.0

    def stop(counts, time):
        nonlocal peak, first
        population = counts.sum()
        if population > peak:
            peak, first = population, time
        return population <= 0.9 * start

    opts = dict(init=initial, seed=rng, stop_fn=stop, rec_every=10**9)
    if series == "recovery_runs":
        _, info = simulation.simulate(
            chunks, 20, 1, mu, max_eff=5_000_000, t_max=1e5, **opts
        )
    else:
        model = variants.VModel(3, row["count_rule"], row["seed_policy"])
        _, info = variants.simulate(
            model, 20, 1, mu, max_eff=6_000_000, t_max=20000, **opts
        )
    assert (
        info["stop_reason"] == "stop_fn"
        and round(first, 3) == float(row["peak_time"])
        and peak - start == int(row["overshoot"])
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "series", choices=["recovery_runs", "variant_recovery", "variant_occupancy"]
    )
    p.add_argument(
        "--row", type=int, help="Zero-based data row; omit to check all observations"
    )
    args = p.parse_args()
    with (DATA / (args.series + ".csv")).open() as f:
        rows = list(csv.DictReader(f))
    selected = rows if args.row is None else [rows[args.row]]
    for row in selected:
        check(args.series, row)
    print(f"{len(selected)} archived observations matched.")
