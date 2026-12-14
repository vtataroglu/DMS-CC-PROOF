"""Spot-check stopped drifts using exact sampling without replacement.

The four-piece example includes empty peers, singles, pairs, two carrier shapes
and the majority club. The cap and reciprocal denominator are integral at the
tested scale. No Monte Carlo draws are used.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb
from collections import Counter

K = 4
FULL = 15
RARE = 8
CLUB = 7
# Rates are exactly on the proved upper boundary.
LAM = Q(201, 200)
MU = Q(201, 200)
N0 = 10**12
B = 10**6
L = B // 5
ZETA = Q(1, 1000*K*K)
BONUS = Q(1, 25*K)
GAP = Q(1, 200*K)


def transfers(profile, trio):
    counts = [sum(bool(p & bit) for p in trio) for bit in (1, 2, 4, 8)]
    modes = sum(1 << j for j, v in enumerate(counts) if v == max(counts) and v > 1)
    if modes == FULL:
        modes = 0
    return [1 << j for j, v in enumerate(counts) if v and not (profile | modes) & (1 << j)]


def check(state, gated=False):
    n = sum(state.values())
    x = n - state[CLUB]
    h = sum(count for profile, count in state.items() if profile & RARE)
    v = sum(count * (K-profile.bit_count()) for profile, count in state.items())
    def f(n, x, h, v):
        return n + ZETA*v - Q(N0*int(h > 0), 2*(x+B)) - BONUS*min(x, L)
    f0 = f(n, x, h, v)
    rates = Counter()
    rates[(1, 1, 0, K)] = LAM

    def record(p, piece, rate):
        new = p | piece
        dn = -int(new == FULL)
        dx = dn + int(p == CLUB) - int(new == CLUB)
        dh = int(new != FULL and bool(new & RARE)) - int(bool(p & RARE))
        rates[(dn, dx, dh, -1)] += rate

    for p, count in state.items():
        missing = [bit for bit in (1, 2, 4, 8) if not p & bit]
        for bit in missing:
            recipient = Q(count, n)
            if gated and not h and state.get(0, 0):
                # Condition on an empty latest arrival. Half the seed calls target it.
                recipient = (recipient + int(p == 0)) / 2
            record(p, bit, recipient / len(missing))
        for trio in combinations_with_replacement(state, 3):
            ways = 1
            for t, need in Counter(trio).items():
                have = state[t] - int(t == p)
                ways *= comb(have, need) if have >= need else 0
            choices = transfers(p, trio)
            for bit in choices:
                record(p, bit, MU*count*ways/(comb(n-1,3)*len(choices)))

    drift = square = Q(0)
    for (dn, dx, dh, dv), rate in rates.items():
        diff = f(n+dn,x+dx,h+dh,v+dv)-f0
        drift += rate*diff
        square += rate*diff*(2*f0+diff)
    assert drift <= -GAP and square <= -GAP*N0
    return drift, square/N0


if __name__ == '__main__':
    results = []
    gated_cases = 0
    for n in (9*N0//10, N0, 11*N0//10):
        for x in (0, 1, L-1, L, L+1, 5*L):
            for h in (0, 1, 2):
                if h > x:
                    continue
                outside = x-h
                state = {CLUB:n-x, 0:outside//3, 1:outside//3,
                         3:outside-2*(outside//3), 8:h//2, 11:h-h//2}
                state = {p:c for p,c in state.items() if c}
                baseline = check(state)
                results.append(baseline)
                if not h and state.get(0,0):
                    assert check(state, gated=True)[1] <= baseline[1]
                    gated_cases += 1
    print('Exact generator cases:', len(results))
    print('Largest G F:', float(max(a for a,b in results)))
    print('Largest G(F^2)/n:', float(max(b for a,b in results)))

    print('Selective-priority squared drift comparisons:', gated_cases)
