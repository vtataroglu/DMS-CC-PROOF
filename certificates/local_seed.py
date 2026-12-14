"""Check the regional W and E1 estimates for local suppression at the seed."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb
from mpmath import iv

from protocol import lms_allowed

for sample in permutations((0, 0, 6)):
    assert set(lms_allowed(0, sample, 3)) == {1, 2}
assert 3 * Q(3, 4) * Q(1, 2) >= 1

iv.dps = 45
I = iv.mpf
# Exhaust all subsets in small empty/club states; the sampled recipient is excluded.
checks = 0
for n in range(5, 22):
    for a in range(1, n):
        club = n - a
        hits = sum(sum(j < a-1 for j in sample) == 2
                   for sample in combinations(range(n-1), 3))
        assert hits == club * comb(a-1, 2)
        checks += 1
# W lower bound: A1^2 / (U*Nplus/mu) at the smallest lambda/U.
assert (Q(6,7) * (1-Q(125,10**9)) * 10)**2 / (6*Q(1001,1000)) > 4
# E1: the fractional loss of the usable squared-time interval.
fraction = iv.log(2)/(3*iv.log(1602))
timeout = 1/(16*(1-fraction))
assert timeout.b < (I(1)/15).a
p_u = I('.799') - I(11)/32 - (I(1)/15-I(1)/16) - 12*iv.exp(-20)
assert p_u.a > I('.45108').b
joint = I('.7617')*I('.999')*(I(13)/16-I('.001'))*I('.45108')
assert joint.a > I('.2785').b
assert Q(2785,10000)/2/400000000 == Q('3.48125e-10')
print(f'{checks} enumerations passed; W margin, E1 timeout < 1/15, p_U > .45108, joint > .2785.')
