"""Recompute the regional input inequalities used in Appendices A and B."""

from fractions import Fraction
import math
from mpmath import iv
from bounds import F_cert, bracket, coeffs, p22s, slope

if not __debug__:
    raise RuntimeError("Run certificates with assertions enabled")

iv.dps = 40
I = iv.mpf
rates = dict(lam=I([1, 30]), U=1, mu=I([1, 5]))
target = I("0.3005")
witness = math.nextafter(float(target.b), math.inf)
assert I(witness).a >= target.b and I(5.2).a >= I("5.2").b
assert (1 - I(1) / 32) ** 2 > target
passed, cells = F_cert(0.25, 5.2, witness, delta=1 / 32)
assert passed and cells == 12125
c, j, k, cutoff = p22s(I(".00012"), I(".002"), I("1e-7"), 200, p0=I(".001").b, **rates)
assert c.a > I(".97473").b and j.b < I(".020924").a and k.b < I(".048014").a
assert cutoff.b < I("5.107").a and (c * target - j * I("5.2") - k).a > I(".136").b
assert (2 * Fraction("5.2") - 10) / 4 == Fraction(".1")
print("E3: 12125 visited cells; F >= 0.3005; small-region margin > 0.136.")

radius, exponent, tolerance = map(I, (".07", ".0225", ".1"))
p_max = iv.sqrt(I(60) / 10**23).b
bounds = coeffs(tolerance, I(".0125"), exponent, I([0, p_max]), **rates)
assert bracket(radius, bounds, exponent).b < 0 and slope(radius, bounds, exponent).b < 0
assert (1 - exponent * bounds["thhi"] * bounds["A2"]).a > 0
assert (radius**2 / (2 * (1 - tolerance) ** 2)).b < (
    tolerance - iv.log(1 + tolerance)
).a
print("E5: inner and outer levels separated; annulus drift negative.")

# Pair-growth bounds from the table in Appendix A, including the finite-size correction.
for r, targets in [
    (".1", (".2354", ".3291", ".7934")),
    (".01", (".5693", ".8074", "1.4254")),
]:
    frequency = I(r)
    minima = [I(23) / 9, I(3) / 2, I(73) / 27]
    losses = [
        I(0),
        3 * frequency + I(1) / 10**6,
        3 * frequency + I(1) / 10**6 + I(4) / 9 * (1 + I(10) / 10**6),
    ]
    for minimum, loss in zip(minima, losses):
        birth = (1 - frequency) ** 3 * minimum - I(9) / 10**6
        for bound, target in zip(
            (
                birth * iv.log(I(3) / 2) - loss * iv.log(2),
                2 * birth * iv.log(I(4) / 3) - loss,
                birth - loss,
            ),
            targets,
        ):
            assert bound.a >= I(target).b
birth = 3 * (I(4) / 5) ** 3 - I(9) / 10**6
loss = I(3) / 5 + I(1) / 10**6
assert (birth * iv.log(I(3) / 2) - loss * iv.log(2)).a > I(".2069").b
assert (2 * birth * iv.log(I(4) / 3) - loss).a > I(".2837").b
assert (birth - loss).a > I(".9359").b
print("R1: both pair-growth rows and the nonempty-peer row verified.")
