"""Verify the regional rate cover, component estimates and stopped drift constants."""

import csv
from collections import Counter
from fractions import Fraction
from pathlib import Path
from mpmath import iv
import bounds as A
from bounds import coeffs_g, conds
from outer_club import theorem_W_unif
from near_club import S, chain_S, leq, set_box

RESIDUAL_COUNT = 12
if not __debug__:
    raise RuntimeError("Certificate checks require assertions")
iv.dps = 45
I = iv.mpf


def stage_constants(lam, mu, N, is_region):
    eps, eps1 = I(".1"), I(".0125")
    beta = iv.sqrt(I(N) / 30)
    p = I([0, (2 / beta).b])
    d, k = I(".07"), I(".0225")
    V1 = d**2 / (2 * (1 - eps) ** 2)
    V2 = eps - iv.log(1 + eps)
    a = A.coeffs(eps, eps1, k, p, lam, 1, mu)
    assert (
        A.bracket(d, a, k).b < 0
        and A.slope(d, a, k).b < 0
        and (1 - k * a["thhi"] * a["A2"]).a > 0
    )
    # Lower bound N0/2; the terms depending on beta/(N-1), 1/beta decrease.
    xi = 3 * (1 + eps) + eps1
    beta_over_n = I(30) * p / 6
    inv_n = I(30) * p**2 / 6
    nu = xi * beta_over_n / (1 - 2 * inv_n)
    g = (
        6 * (1 - eps) * (1 - nu) ** 2
        - 3 * (1 + eps + eps1 + xi**2 * beta_over_n / (1 - inv_n))
        - p
    )
    assert g.a > 2
    s0 = I(4) / 3 * (1 - eps) * (1 - iv.exp(-I(".2")))
    Ca = (
        (18 * I(".2") + iv.log(32))
        * 2
        * iv.sqrt(2)
        * (30 if is_region else 6 * mu / lam)
        / s0
    )
    Cb = 2 * iv.sqrt(72) / (lam * g)
    assert Ca.b < 2800 and Cb.b < 9

    # T_DD <= beta (2800+9 log(beta)) <= 2810 beta^2, beta>=1.
    def exit_bound(k, gap, bbar, coef):
        # exp(-k gap b)*(1+bbar coef b^2) decreases if k gap b>=2.
        assert (k * gap * beta).a > 2
        return -k * gap * beta + iv.log(1 + bbar * coef * beta**2)

    bbar = k * iv.sqrt(2) * iv.exp(a["omega"]) * lam * a["Qh"] / 2
    assert exit_bound(k, V2 - V1, bbar, 2810).b < -100
    print("A2-K: log(p_A)<-100; Ca<2800 Cb<9", flush=True)
    ulo, uhi, h, kap = I(".30"), I("2.4"), I(".0004"), I(".0005")
    assert (ulo - 1 - iv.log(ulo)).a > 0.5 and (uhi - 1 - iv.log(uhi)).a > 0.5
    ag = coeffs_g(ulo, uhi, h, kap, p, lam, 1, mu)
    din = iv.sqrt(2 * ulo**2 * V1)
    cin = ag["cF"] * din**2 - ag["A1"] * din - ag["A0"]
    lead = ag["cF"] - kap * ag["thhi"] * ag["A2"]
    assert lead.a > 0 and (-2 * lead * din + ag["A1"]).b < 0
    assert (
        -cin + kap * ag["thhi"] * (ag["A2"] * din**2 + ag["A02"])
    ).b < 0 and cin.a > I(".00027").b
    assert (h / (3 * uhi + h)).a > I("1e-7").b
    b3 = kap * iv.sqrt(2) * iv.exp(ag["omega"]) * lam * ag["Qh"] / 2
    assert (
        b3.b < 20
        and exit_bound(kap, I(".246"), b3, 32 * iv.sqrt(2) * I(".254") / cin).b < -100
    )
    print("A3-ii: m_in>", float(cin.a), "bbar<20, log(exit)<-100", flush=True)
    # E5 D1 sufficient conditions; use the lower population bound N0/2.
    for l in range(int(lam.a), int(lam.b) + 1):
        assert conds(
            I(N) / 2,
            I([l, min(int(lam.b), l + 1)]),
            1,
            mu,
            I(".2"),
            10,
            eps,
            eps1,
            M=iv,
        )[0]
    r = (1 + eps + eps1 + xi**2 * beta_over_n / (1 - inv_n) + p / 3) / (
        2 * (1 - eps) * (1 - nu) ** 2
    )
    assert (
        r.b < I(".6182").a
        and ((1 + iv.sqrt(r)) / (1 - iv.sqrt(r))).b < 9
        and (1 - r**9 - I(3) / 16).a > I(".799").b
    )
    print("E5: D1, r<0.6182, threshold<9, P154>0.799", flush=True)
    if is_region:
        ok, checks, ww = theorem_W_unif(
            N,
            lam,
            1,
            mu,
            etaW=I(".05"),
            eps0=I("1e-7"),
            etaB=I(".002"),
            th1=I(1),
            th2=I(".03"),
            arrival_fraction=I(".0005"),
        )
        assert ok, checks
        assert ww["ca"].b < 13 and ww["cb"].b < 28
        print("W: 16 rate and deadline checks passed")
    return dict(
        Vstart=I(".254"),
        m_in=(I(".00005") if is_region else cin.a),
        Ca=(I(2800) if is_region else Ca.b),
        Cb=(I(9) if is_region else Cb.b),
        kapA=kap,
        bbarA=I(20),
    )


U_THRESHOLD = 10**1000


def cell(l, m, K, threshold, divs=8, t=None, t3=1e14):
    # Enclose the whole unbounded population range using sigma=1/sqrt(log beta).
    bmin = iv.sqrt(l.a * I(threshold) / (6 * m.b))
    ell = iv.log(bmin)
    sigma = (1 / iv.sqrt(ell)).b
    vmax = (ell**6 / bmin).b
    assert ell.a > 6
    # Witness selection only. All checks use the interval rates below.
    if t is None:
        t = 50 * float(m.b) ** 0.5 / float(l.a)
    worst = 0
    for i in range(divs):
        lo = (sigma * i / divs).a
        hi = (sigma * (i + 1) / divs).b
        set_box(lo, hi, vmax)
        try:
            ok, tiny, q = chain_S(l, I(1), m, I(".000004"), I(t), I(t3), K)
        except (ValueError, ZeroDivisionError) as ex:
            return str(ex)
        bad = [key for key, v in ok.items() if not v]
        if bad:
            return "/".join(bad)
        # Poisson upper-tail Chernoff requires the cutoff to exceed the mean.
        if not leq(q["TU"] * l, S(I(".001") * 6 * m / l, 2, 0)):
            return "upper-tail mean"
        lmin = 1 / hi**2
        assert (
            len(tiny) == RESIDUAL_COUNT
            and {"arrivals_first_horizon", "arrivals_second_horizon"} <= tiny.keys()
        )
        for key, bound in tiny.items():
            if (
                bound.c.b >= 0
                or bound.p < 0
                or (bound.p == 0 and bound.q < 0)
                or (bound.p and (bound.p * lmin + I(bound.q) / 2).a <= 0)
            ):
                return "tiny sign " + key
            log_upper = bound.c.b * iv.exp(lmin * bound.p) * lmin ** (I(bound.q) / 2)
            if log_upper.b >= -20:
                return "tiny size " + key
        worst = max(worst, int(iv_floor(q["TU"].conv(1, 2).b)) + 1)
    return worst


def rate_interval(lower, upper):
    def exact(value):
        return I(value.numerator) / value.denominator

    return I([exact(lower).a, exact(upper).b])


def iv_floor(value):
    integer = int(value)
    assert I(integer) <= value and value < I(integer + 1)
    return integer


def cover_region():
    K = stage_constants(I([1, 30]), I([1, 5]), 10**60, True)
    pending = [tuple(map(Fraction, (1, 30, 1, 5)))]
    rejected = Counter()
    count = 0
    area = Fraction(0)
    largest = 0
    path = Path(__file__).resolve().parents[1] / "verification/rate_boxes.csv"
    from tempfile import NamedTemporaryFile

    final = path
    with NamedTemporaryFile(dir=final.parent, suffix=".tmp", delete=False) as temp:
        path = Path(temp.name)
    with path.open("w") as out:
        writer = csv.writer(out)
        writer.writerow(
            [
                "lambda_min",
                "lambda_max",
                "mu_min",
                "mu_max",
                "sigma_boxes",
                "C_TU_upper",
            ]
        )
        while pending:
            a, b, c, d = pending.pop()
            value = cell(rate_interval(a, b), rate_interval(c, d), K, U_THRESHOLD)
            if isinstance(value, str):
                rejected[value] += 1
                if max(b / a, d / c) < Fraction(10001, 10000):
                    raise ValueError((a, b, c, d, value))
                if b / a > d / c:
                    mid = (a + b) / 2
                    pending.extend([(a, mid, c, d), (mid, b, c, d)])
                else:
                    mid = (c + d) / 2
                    pending.extend([(a, b, c, mid), (a, b, mid, d)])
                continue
            upper = value
            writer.writerow([a, b, c, d, 8, upper])
            area += (Fraction(b) - Fraction(a)) * (Fraction(d) - Fraction(c))
            count += 1
            largest = max(largest, upper)
    # Independent sweep over the saved rectangles: check every vertical strip.
    with path.open() as saved:
        rows = list(csv.DictReader(saved))
    rectangles = [
        tuple(
            Fraction(row[key])
            for key in ("lambda_min", "lambda_max", "mu_min", "mu_max")
        )
        for row in rows
    ]
    edges = sorted({x for a, b, _, _ in rectangles for x in (a, b)})
    assert edges[0] == 1 and edges[-1] == 30
    for x, y in zip(edges, edges[1:]):
        spans = sorted((c, d) for a, b, c, d in rectangles if a <= x and y <= b)
        assert spans[0][0] == 1 and spans[-1][1] == 5
        assert all(first[1] == second[0] for first, second in zip(spans, spans[1:]))
    assert all(1 <= a < b <= 30 and 1 <= c < d <= 5 for a, b, c, d in rectangles)
    assert area == sum((b - a) * (d - c) for a, b, c, d in rectangles) == 116
    assert count == len(rectangles) == 1115 and all(
        int(row["sigma_boxes"]) == 8 for row in rows
    )
    prob = I(".799") - I(".34375") - RESIDUAL_COUNT * iv.exp(-20)
    assert prob.a > I(".45524").b
    assert largest <= 30846
    path.replace(final)
    print("Residual failure terms:", RESIDUAL_COUNT, "each below exp(-20).")
    print("Uniform U probability > 0.45524; coverage sweep passed.")
    print(
        "U: complete dyadic cover; leaves",
        count,
        "sigma boxes",
        8 * count,
        "area",
        area,
        "max C_TU",
        largest,
    )
    print("Subdivision reasons", rejected.most_common(8))


if __name__ == "__main__":
    cover_region()
    # Lemma 1: the finite-population factors eventually exceed .95.
    assert (I("1.5") * I(".95")**3).a > I("1.27").b
    assert ((I("1.27") - I("1.01")*22/20)/22).a > I(".005").b
    assert (I("1.01")/I("1.27")).b < I(".8").a
    assert (1 - I(3)/32 - I(".01")).a > I(".7617").b
    assert (I(".999") * I("1.0005")).b < I(".9995").a
    assert (I(10) / iv.sqrt(I(".999"))).b < 100
    assert (I(".0505") / I(".999")).b < I(".06").a
    assert (I(".51") * I(".95") * I(".999")**2).a > I(".48").b
    product = I(".7617") * I(".999") * (I(13) / 16 - I(".001")) * I(".45524")
    assert product.a > I(".2811").b
    a = Fraction(66, 100) * Fraction(1, 88) * Fraction(2, 10**6) / 6
    assert a == Fraction(1, 400000000)
    b = a * Fraction(2811, 10000) / 2
    assert b == Fraction("3.51375e-10")
    print("Regional composition: Pi > 0.2811; a = 1/400000000; b =", b)
