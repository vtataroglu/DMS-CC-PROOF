"""Compare the reference protocol, strict global MS and the Appendix D hybrid seed."""

import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from variants import VModel, simulate


class GlobalMode(VModel):
    """One source per peer contact, including null self-contacts (Reddyvari et al., Sec. III-B)."""

    def __init__(self):
        super().__init__(3, "exclude", "global")
        self.transfer = np.zeros((8, 7, 7, 3))
        for suppressed in range(8):
            for recipient in range(7):
                for source in range(7):
                    allowed = [
                        i
                        for i in range(3)
                        if (source & ~recipient & ~suppressed) >> i & 1
                    ]
                    for i in allowed:
                        self.transfer[suppressed, recipient, source, i] = 1 / len(
                            allowed
                        )

    def probs(self, c):
        counts = c @ self.hasbit
        modes = counts == counts.max()
        mask = 0 if all(modes) else sum(1 << i for i in range(3) if modes[i])
        return np.einsum("sbj,b->sj", self.transfer[mask], c / c.sum()), None


class HybridSeed(VModel):
    """Local peer rule, gated 1/2 mixture of random-useful and globally suppressing seed."""

    def __init__(self):
        super().__init__(3, "exclude", "global")

    def seed_P(self, c, Ps):
        random = self.miss / self.nmiss[:, None]
        if np.count_nonzero(c[[1, 2, 4]]) <= 1:
            return random
        return (random + super().seed_P(c, Ps)) / 2


def run(job):
    policy, rep = job
    model = {"reference": VModel, "global_ms": GlobalMode, "hybrid_seed": HybridSeed}[
        policy
    ]()
    seed = 290000 + rep
    peak = 4000
    first = 0.0

    def stop(counts, t):
        nonlocal peak, first
        n = counts.sum()
        if n > peak:
            peak, first = n, t
        return n <= 3600

    _, info = simulate(
        model,
        20,
        1,
        5,
        init={6: 4000},
        t_max=20000,
        rec_every=10**9,
        stop_fn=stop,
        seed=seed,
    )
    assert info["stop_reason"] == "stop_fn"
    return [policy, rep, seed, first, int(peak) - 4000]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    jobs = [
        (p, i) for p in ["reference", "global_ms", "hybrid_seed"] for i in range(20)
    ]
    with ProcessPoolExecutor(6) as pool:
        rows = list(pool.map(run, jobs))
    with args.output.open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["policy", "replicate", "rng_seed", "peak_time", "overshoot"])
        writer.writerows(rows)
