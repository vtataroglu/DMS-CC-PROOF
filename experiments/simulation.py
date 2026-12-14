"""Effective-event Gillespie simulation for the random-useful seed."""

import itertools
import numpy as np


def lms_allowed(S, samples, m):
    z = [sum((b >> i & 1 for b in samples)) for i in range(m)]
    zmax = max(z) if z else 0
    Ms = {i for i in range(m) if z[i] == zmax and z[i] > 1}
    D = set() if len(Ms) == m else Ms
    union = 0
    for b in samples:
        union |= b
    return [i for i in range(m) if union >> i & 1 and (not S >> i & 1) and (i not in D)]


class Model:

    def __init__(self, m):
        self.m = m
        self.K = (1 << m) - 1
        self.FULL = self.K
        K = self.K
        W = np.zeros((K, K, K, K, m))
        for S in range(K):
            for a, b, d in itertools.product(range(K), repeat=3):
                A = lms_allowed(S, (a, b, d), m)
                for j in A:
                    W[S, a, b, d, j] = 1.0 / len(A)
        self.W = W.reshape(K, K**3, m)
        self.I = np.eye(K)
        self.miss = np.array(
            [[0.0 if S >> j & 1 else 1.0 for j in range(m)] for S in range(K)]
        )
        self.nmiss = self.miss.sum(1)

    def peer_P(self, c):
        K, m = (self.K, self.m)
        N = int(c.sum())
        if N >= 4:
            I = self.I
            Cp = c[None, :] - I
            X = Cp[:, :, None, None]
            Y = Cp[:, None, :, None] - I[None, :, :, None]
            Z = Cp[:, None, None, :] - I[None, :, None, :] - I[None, None, :, :]
            T = (X * Y * Z).reshape(K, K**3) / ((N - 1.0) * (N - 2.0) * (N - 3.0))
            return np.einsum("sb,sbj->sj", T, self.W)
        P = np.zeros((K, m))
        peers = [t for t in range(K) for _ in range(int(c[t]))]
        for S in range(K):
            if c[S] == 0 or N < 2:
                continue
            others = list(peers)
            others.remove(S)
            perms = list(itertools.permutations(range(len(others))))
            for pm in perms:
                smp = [others[i] for i in pm]
                A = lms_allowed(S, smp, m)
                for j in A:
                    P[S, j] += 1.0 / len(A) / len(perms)
        return P


def simulate(
    m,
    lam,
    U,
    mu,
    init=None,
    max_eff=10**7,
    t_max=float("inf"),
    rec_every=200,
    seed=0,
    stop_below=None,
    model=None,
    stop_fn=None,
    observe_hold=None,
):
    md = model or Model(m)
    K, FULL = (md.K, md.FULL)
    rng = np.random.default_rng(seed)
    c = np.zeros(K)
    if init:
        for k, v in init.items():
            c[k] += v
    t = 0.0
    ev = 0
    rec = []
    reason = "max_eff"
    while ev < max_eff:
        N = c.sum()
        if ev % rec_every == 0:
            rec.append((t, N, *c))
            if stop_below is not None and N <= stop_below:
                reason = "stop_below"
                break
        if stop_fn is not None and stop_fn(c, t):
            rec.append((t, N, *c))
            reason = "stop_fn"
            break
        if N >= 2:
            Pr = mu * c[:, None] * md.peer_P(c)
        else:
            Pr = np.zeros((K, md.m))
        Sr = (
            (U * c / N)[:, None] * md.miss / md.nmiss[:, None]
            if N > 0
            else np.zeros((K, md.m))
        )
        rates = np.concatenate(([lam], (Pr + Sr).ravel()))
        R = rates.sum()
        dt = rng.exponential(1.0 / R)
        if observe_hold is not None:
            observe_hold(t, min(t + dt, t_max), int(N))
        if t + dt > t_max:
            t = t_max
            reason = "t_max"
            break
        t += dt
        ev += 1
        k = rng.choice(len(rates), p=rates / R)
        if k == 0:
            c[0] += 1
            continue
        k -= 1
        S, j = divmod(k, md.m)
        c[S] -= 1
        new = S | 1 << j
        if new != FULL:
            c[new] += 1
    rec.append((t, c.sum(), *c))
    return (np.array(rec), {"events": ev, "stop_reason": reason})
