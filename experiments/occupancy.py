"""Simulate a finite-window occupancy sweep, including both clipped boundary holds."""

import argparse
import csv
import gzip
import io
import math
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import zlib

import numpy as np
from simulation import simulate

DATA = Path(__file__).resolve().parents[1] / "data"
START, END = 2000.0, 20000.0
LEVELS = (25, 50, 75, 90, 95, 99)


def measure(job):
    arrival, contact, seed_rate, replicate, rng_seed = job
    mass = defaultdict(float)

    def observe(left, right, population):
        if right > START:
            mass[population] += right - max(START, left)

    _, info = simulate(
        3,
        arrival,
        seed_rate,
        contact,
        t_max=END,
        max_eff=30_000_000,
        rec_every=10**9,
        seed=rng_seed,
        observe_hold=observe,
    )
    total = math.fsum(mass.values())
    assert info["stop_reason"] == "t_max" and abs(total - (END - START)) < 1e-8
    counts = sorted(mass)
    cumulative = np.cumsum([mass[n] for n in counts])
    mean = math.fsum(n * t for n, t in mass.items()) / total
    quantiles = [counts[np.searchsorted(cumulative, total * p / 100)] for p in LEVELS]
    return [*job, info["events"], START, END, total, mean, *quantiles], sorted(
        mass.items()
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("series", choices=["original", "additional"])
    parser.add_argument("output", type=Path, help="Output directory for this replay")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if args.series == "original":
        with (DATA / "occupancy_quantiles.csv").open() as f:
            jobs = [
                (
                    float(r["lambda"]),
                    float(r["mu"]),
                    float(r["U"]),
                    int(r["replicate"]),
                    int(r["rng_seed"]),
                )
                for r in csv.DictReader(f)
            ]
    else:
        jobs = [
            (20.0, mu, 1.0, rep, zlib.crc32(f"occupancy-{mu}-{rep}".encode("ascii")))
            for mu in (0.5, 1.0, 2.0, 5.0, 10.0, 20.0)
            for rep in range(3, 10)
        ]
    with ProcessPoolExecutor(8) as pool, (args.output / "quantiles.csv").open(
        "w", newline=""
    ) as f, (args.output / "residence.csv.gz").open("wb") as raw, gzip.GzipFile(
        filename="", fileobj=raw, mode="wb", mtime=0
    ) as gz, io.TextIOWrapper(
        gz, encoding="ascii", newline=""
    ) as stream:
        summary, hist = csv.writer(f), csv.writer(stream)
        keys = ["lambda", "mu", "U", "replicate"]
        summary.writerow(
            keys
            + ["rng_seed", "events", "start", "end", "duration", "N_mean"]
            + [f"N_q{p}" for p in LEVELS]
        )
        hist.writerow(keys + ["N", "duration"])
        for row, mass in pool.map(measure, jobs):
            summary.writerow(row)
            hist.writerows([*row[:4], n, t] for n, t in mass)
            print("Completed", row[:4], flush=True)


if __name__ == "__main__":
    main()
