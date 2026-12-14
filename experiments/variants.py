"""Three seed policies and two recipient-count conventions."""

import itertools
import numpy as np


def mode_D(z, m):
    zmax = max(z) if len(z) else 0
    Ms = {i for i in range(m) if z[i] == zmax and z[i] > 1}
    return set() if len(Ms) == m else Ms


def z_counts(S, samples, m, count_rule):
    z = [sum((b >> i & 1 for b in samples)) for i in range(m)]
    if count_rule == "include":
        z = [z[i] + (S >> i & 1) for i in range(m)]
    return z


def peer_allowed(S, samples, m, count_rule):
    D = mode_D(z_counts(S, samples, m, count_rule), m)
    union = 0
    for b in samples:
        union |= b
    return [i for i in range(m) if union >> i & 1 and (not S >> i & 1) and (i not in D)]


def seed_local_allowed(S, samples, m, count_rule):
    D = mode_D(z_counts(S, samples, m, count_rule), m)
    return [i for i in range(m) if not S >> i & 1 and i not in D]


class VModel:

    def __init__(self, m=3, count_rule="exclude", seed_policy="random"):
        assert count_rule in ("exclude", "include") and seed_policy in (
            "random",
            "local",
            "global",
        )
        self.m, self.count_rule, self.seed_policy = (m, count_rule, seed_policy)
        self.K = K = (1 << m) - 1
        self.FULL = K
        Wp = np.zeros((K, K, K, K, m))
        Ws = np.zeros((K, K, K, K, m))
        for S in range(K):
            for a, b, d in itertools.product(range(K), repeat=3):
                A = peer_allowed(S, (a, b, d), m, count_rule)
                for j in A:
                    Wp[S, a, b, d, j] = 1.0 / len(A)
                A = seed_local_allowed(S, (a, b, d), m, count_rule)
                for j in A:
                    Ws[S, a, b, d, j] = 1.0 / len(A)
        self.Wp = Wp.reshape(K, K**3, m)
        self.Ws = Ws.reshape(K, K**3, m)
        self.I = np.eye(K)
        self.miss = np.array(
            [[0.0 if S >> j & 1 else 1.0 for j in range(m)] for S in range(K)]
        )
        self.nmiss = self.miss.sum(1)
        self.hasbit = np.array(
            [[1.0 if S >> j & 1 else 0.0 for j in range(m)] for S in range(K)]
        )

    def _small(self, c, fn):
        K, m = (self.K, self.m)
        N = int(c.sum())
        P = np.zeros((K, m))
        peers = [t for t in range(K) for _ in range(int(c[t]))]
        for S in range(K):
            if c[S] == 0 or N < 2:
                continue
            others = list(peers)
            others.remove(S)
            perms = list(itertools.permutations(range(len(others))))
            for pm in perms:
                A = fn(S, [others[i] for i in pm], m, self.count_rule)
                for j in A:
                    P[S, j] += 1.0 / len(A) / len(perms)
        return P

    def probs(self, c):
        K = self.K
        N = int(c.sum())
        if N >= 4:
            I = self.I
            Cp = c[None, :] - I
            X = Cp[:, :, None, None]
            Y = Cp[:, None, :, None] - I[None, :, :, None]
            Z = Cp[:, None, None, :] - I[None, :, None, :] - I[None, None, :, :]
            T = (X * Y * Z).reshape(K, K**3) / ((N - 1.0) * (N - 2.0) * (N - 3.0))
            Pp = np.einsum("sb,sbj->sj", T, self.Wp)
            Ps = (
                np.einsum("sb,sbj->sj", T, self.Ws)
                if self.seed_policy == "local"
                else None
            )
            return (Pp, Ps)
        Pp = self._small(c, peer_allowed)
        Ps = None
        if self.seed_policy == "local":
            Ps = (
                self._small(c, seed_local_allowed)
                if N >= 2
                else self.miss / self.nmiss[:, None]
            )
        return (Pp, Ps)

    def seed_P(self, c, Ps):
        if self.seed_policy == "random":
            return self.miss / self.nmiss[:, None]
        if self.seed_policy == "local":
            return Ps
        y = c @ self.hasbit
        ymax = y.max()
        Ms = y == ymax
        D = np.zeros(self.m, bool) if Ms.all() else Ms
        A = self.miss * (~D)[None, :]
        n = A.sum(1, keepdims=True)
        return np.divide(A, n, out=np.zeros_like(A), where=n > 0)


def simulate(
    md,
    lam,
    U,
    mu,
    init=None,
    max_eff=10**7,
    t_max=float("inf"),
    rec_every=200,
    seed=0,
    stop_fn=None,
):
    K, FULL, m = (md.K, md.FULL, md.m)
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
        if stop_fn is not None and stop_fn(c, t):
            rec.append((t, N, *c))
            reason = "stop_fn"
            break
        if N >= 2:
            Pp, Ps = md.probs(c)
            Pr = mu * c[:, None] * Pp
        else:
            Pr = np.zeros((K, m))
            Ps = md.miss / md.nmiss[:, None]
        if N > 0:
            Q = (
                md.seed_P(c, Ps)
                if N >= 2 or md.seed_policy != "local"
                else md.miss / md.nmiss[:, None]
            )
            Sr = (U * c / N)[:, None] * Q
        else:
            Sr = np.zeros((K, m))
        rates = np.concatenate(([lam], (Pr + Sr).ravel()))
        R = rates.sum()
        dt = rng.exponential(1.0 / R)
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
        S, j = divmod(k, m)
        c[S] -= 1
        new = S | 1 << j
        if new != FULL:
            c[new] += 1
    rec.append((t, c.sum(), *c))
    return (np.array(rec), {"events": ev, "stop_reason": reason})
