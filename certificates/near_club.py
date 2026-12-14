"""Scaled outward-rounded interval expressions for E0 through E5."""

from mpmath import iv

iv.dps = 45
I = iv.mpf
IVT = type(I(1))


class Box:
    sig = None
    v = None
    g = None
    point = False


BOX = Box()


def set_box(sa, sb, v1):
    BOX.sig = iv.mpf([sa, sb])
    BOX.v = iv.mpf([0, v1])
    assert (
        0 <= sa < sb and iv.mpf(sb).b < iv.exp(iv.mpf(-0.5)).a
    ), "sigma exceeds the monotonicity range"
    ga = (iv.mpf(sb) ** 2 * iv.log(iv.mpf(sb))).a
    gb = iv.mpf(0) if sa == 0 else (iv.mpf(sa) ** 2 * iv.log(iv.mpf(sa))).b
    assert ga <= gb
    BOX.g = iv.mpf([ga, gb])
    BOX.point = False


def set_point(beta):
    l = iv.log(beta)
    s = 1 / iv.sqrt(l)
    BOX.sig = iv.mpf(s)
    BOX.v = iv.mpf(l**6 / beta)
    BOX.g = iv.mpf(s**2 * iv.log(s))
    BOX.point = True


def sigpow(e):
    if e < 0:
        raise ValueError("negative sigma power")
    return iv.mpf(1) if e == 0 else BOX.sig**e


class S:
    __slots__ = ("c", "p", "q")

    def __init__(self, c, p=0, q=0):
        self.c = c if isinstance(c, IVT) else iv.mpf(c)
        self.p = p
        self.q = q

    def conv(self, P, Q):
        d = P - self.p
        if d < 0 or (d == 0 and Q < self.q):
            raise ValueError("invalid dominant scale")
        e = 12 * d + Q - self.q
        if e < 0:
            raise ValueError(f"undefined scale conversion (d={d}, Q-q={Q - self.q})")
        f = sigpow(e)
        if d > 0:
            f = f * BOX.v**d
        return self.c * f

    def __add__(a, b):
        b = toS(b)
        P, Q = max((a.p, a.q), (b.p, b.q))
        return S(a.conv(P, Q) + b.conv(P, Q), P, Q)

    __radd__ = __add__

    def __neg__(a):
        return S(-a.c, a.p, a.q)

    def __sub__(a, b):
        return a + -toS(b)

    def __rsub__(a, b):
        return toS(b) + -a

    def __mul__(a, b):
        b = toS(b)
        return S(a.c * b.c, a.p + b.p, a.q + b.q)

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = toS(b)
        if b.c.a <= 0 <= b.c.b:
            raise ZeroDivisionError("divisor contains zero")
        return S(a.c / b.c, a.p - b.p, a.q - b.q)

    def __rtruediv__(a, b):
        return toS(b) / a

    def __pow__(a, n):
        r = S(1)
        for _ in range(n):
            r = r * a
        return r


def toS(x):
    return x if isinstance(x, S) else S(x)


def ssqrt(a):
    if a.p % 2 or a.q % 2:
        raise ValueError("sqrt: odd scale exponent")
    if a.c.a < 0:
        raise ValueError("sqrt: negative")
    return S(iv.sqrt(a.c), a.p // 2, a.q // 2)


def slog(a, upper=False):
    if a.c.a > 0:
        lc = iv.log(a.c)
    else:
        if not upper:
            raise ValueError("log: coefficient contains zero")
        # Callers request only an upper bound here; the true lower endpoint can be unbounded.
        lc = iv.log(a.c.b).b
    if a.p == 0 and a.q == 0:
        return S(lc)
    return S(a.p + BOX.sig**2 * lc - a.q * BOX.g, 0, 2)


def smax(a, b):
    a = toS(a)
    b = toS(b)
    P, Q = max((a.p, a.q), (b.p, b.q))
    ca = a.conv(P, Q)
    cb = b.conv(P, Q)
    return S(iv.mpf([max(ca.a, cb.a), max(ca.b, cb.b)]), P, Q)


def smin(a, b):
    a = toS(a)
    b = toS(b)
    P, Q = max((a.p, a.q), (b.p, b.q))
    ca = a.conv(P, Q)
    cb = b.conv(P, Q)
    return S(iv.mpf([min(ca.a, cb.a), min(ca.b, cb.b)]), P, Q)


THETA = iv.mpf([0, 1])


def sfloor(a):
    return a - S(THETA)


def sceil(a):
    return a + S(THETA)


def leq(a, b):
    d = toS(b) - toS(a)
    return bool(d.c.a >= 0)


M0, KX, LAM1, LAM3 = (200, 100, 10, 8)
ETAB, KP, CD, UETAXP, EPS1 = map(I, (".002", "5.2", ".1", ".00012", ".0125"))
LN2, LN15 = (iv.log(2), iv.log(I(3) / 2))
H_A = I(3) / 4 * iv.log(I(3) / 4) - I(3) / 4 + 1
H_D = I(5) / 3 * iv.log(I(5) / 3) - I(5) / 3 + 1


def chain_S(lam, U, mu, cU, tauT, tau3, K):
    lam = iv.mpf(lam)
    U = iv.mpf(U)
    mu = iv.mpf(mu)
    nu0 = 6 * mu / lam
    nlo = (1 - ETAB / 2) * nu0
    nhi = (1 + ETAB / 2) * nu0
    l0 = iv.log(nu0)
    if BOX.point:
        eh = iv.mpf(cU) / (2 + iv.mpf(l0) * BOX.sig**2)
    else:
        ehmax = (iv.mpf(cU) / (2 + iv.mpf(l0) * BOX.sig**2)).b
        eh = iv.mpf([0, ehmax])
    e0 = S(eh, 0, -2)
    bb = S(1, 1, 0)
    Nlo = S(nlo, 2, 0)
    Nhi = S(nhi, 2, 0)
    N0 = S(nu0, 2, 0)
    n1 = Nlo - 1
    n2 = (Nlo - 1) * (Nlo - 2)
    n3 = n2 * (Nlo - 3)
    sqN = S(iv.sqrt(lam * nhi / mu), 1, 0)
    Hc = e0 * sqN
    lam, U, mu = map(S, (lam, U, mu))
    om = 1 - e0
    L3 = 3 * M0

    def Xof(a, b):
        return (a + b + Hc) / om

    def dA(bmax, Xb):
        Hb = e0 * Xb + Hc
        return (
            3 * mu * (bmax + Hb) / n1 + 3 * mu * Xb**2 / n2 + mu * Xb**3 / n3 + U / Nlo
        )

    def ratio_b(Lev, alo, ahi, upf):
        best = None
        for a in (alo, ahi):
            Xb = Xof(a, Lev)
            Hb = e0 * Xb + Hc
            dl = (
                3 * mu * (Lev - 1 + Hb) / n1
                + 3 * mu * ((a + Lev) ** 2 + 2 * Hb * Xb) / n2
                + mu * Xb**3 / n3
                + U / Nlo
            )
            r = dl / (upf * a)
            best = r if best is None else smax(best, r)
        return best

    def ratio_c(Lv, alo, ahi, bmin, Xcap, upf):
        best = None
        for a in (alo, ahi):
            f1 = (
                3
                * mu
                / n1
                * (
                    (Lv - 1) / (a * bmin)
                    + e0 / om * (1 / bmin + Lv / (a * bmin) + 1 / a)
                    + Hc / (om * a * bmin)
                )
            )
            Hb = e0 * Xcap + Hc
            f2 = 3 * mu / n2 * ((a + Lv) ** 2 + 2 * Hb * Xcap) / (a * bmin)
            f3 = mu * Xcap**3 / n3 / (a * bmin)
            f4 = U / Nlo / (a * bmin)
            r = Lv * (f1 + f2 + f3 + f4) / upf
            best = r if best is None else smax(best, r)
        return best

    def deltaw(Lv, Xcap):
        Hb = e0 * Xcap + Hc
        return (
            3 * mu * (Lv - 1 + Hb) / n1
            + 3 * mu * (Xcap**2 + 2 * Hb * Xcap) / n2
            + mu * Xcap**3 / n3
            + U / Nlo
        )

    T = S(tauT, 1, 1)
    t3a = S(tau3, 0, 2)
    ok = {}
    tiny = {}
    q = {}
    X12 = KX * bb + 2 * lam * T
    X123 = KX * bb + 2 * lam * (T + t3a)
    lbm = slog(bb / M0)
    V0 = X123 / bb + 3 * lbm
    Vcap = 32 * V0
    X4 = smax((bb * (2 * Vcap + 6 * LN2) + Hc) / om, sqN)
    X34 = smax(X123, X4)
    ok["X34 < N_lo/4"] = leq(X34, Nlo / 4)
    rX = X34 / (Nlo - 2)
    phi0 = (1 - rX) ** 2
    upf = 3 * mu * phi0 / (Nhi - 1)
    dany = 3 * mu * X12 / n1 + U / Nlo
    Lany = sfloor(lam / (4 * dany))
    many = sceil(Lany / 2)
    Lb1 = sfloor(many / LAM1)
    mb1 = sceil(Lb1 / 2)
    ok["m_b1 >= 4 m0 + 1 (E2: at most one type below 2m0)"] = leq(4 * M0 + 1, mb1)
    tlift = 40 * Lany / (3 * lam)
    kk = smin(upf * (LN15 - iv.mpf("0.2")), 2 * U / (3 * Nhi) * LN2)
    t0 = 4 * many / lam
    lnLb1 = slog(Lb1 + 1, upper=True)
    TE1 = ssqrt(t0**2 + 128 * lnLb1 / (kk * lam))
    Tn = tlift + TE1
    ok["E0-E1: t_lift + T_E1 <= T"] = leq(Tn, T)
    dE2 = 3 * mu * X123 / n1 + U / Nlo
    La2 = smin(sfloor(lam / (4 * dE2)), many)
    ma2 = sceil(La2 / 2)
    rE2 = ratio_c(2 * M0, ma2, X123, mb1 - 2 * M0, X123, upf)
    g3 = upf * ma2 * (mb1 - 2 * M0) * (1 - 2 * rE2)
    t3 = 40 * M0 / g3
    ok["E2: t3 <= t3a"] = leq(t3, t3a)
    d34 = 3 * mu * X34 / n1 + U / Nlo
    La34 = sfloor(lam / (4 * d34))
    ma34 = sceil(La34 / 2)
    Lb3 = sfloor(ma34 / LAM3)
    mb3 = sceil(Lb3 / 2)
    ok["E3: m_b3 >= 3 m0 + 2"] = leq(L3 + 2, mb3)
    ok["E0: L_any d_any <= lam/4"] = True
    r2 = ratio_b(Lb1, many, X12, upf)
    ok["E1: r2 <= 0.2"] = leq(r2, iv.mpf("0.2"))
    d2 = dA(Lb1, X12)
    ok["E1: X12 d2 <= lam/4"] = leq(X12 * d2, lam / 4)
    rb2 = ratio_b(Lb1, ma2, X123, upf)
    ok["E2: rb2 <= 1/2"] = leq(rb2, iv.mpf("0.5"))
    ok["E2: rE2 <= 1/4"] = leq(rE2, iv.mpf("0.25"))
    ok["E3: m_a2 >= L_a34"] = leq(La34, ma2)
    ok["E3: m_b1 >= L_b3"] = leq(Lb3, mb1)
    ok["E3: m_a34 >= m0"] = leq(M0, ma34)
    rb34 = ratio_b(Lb3, ma34, X34, upf)
    ok["E3: rb34 <= 1/2"] = leq(rb34, iv.mpf("0.5"))
    r3 = ratio_c(L3, ma34, X34, mb3 - L3, X34, upf)
    ok["E3: r3 <= 1/2"] = leq(r3, iv.mpf("0.5"))
    L0 = 3 * lbm + (KP - 3)
    VL = V0 / L0
    lnVL = S(iv.log(iv.mpf([max(VL.conv(0, 0).a, 1), max(VL.conv(0, 0).b, 1)])))
    t1p = 4 * bb / lam * lnVL
    T2p = 16 * 64 * L0 * bb / (lam * CD)
    T4 = t1p + T2p
    ok["E3: X4 <= 1.2e-4 N_lo"] = leq(X4, Nlo * UETAXP)
    T5 = bb * (32 * iv.sqrt(2)) * K["Vstart"] / (lam * K["m_in"])
    b0p = S(iv.sqrt(1 + ETAB / 2), 1, 0)
    T6 = b0p * (S(K["Ca"]) + S(K["Cb"]) * slog(b0p * (16 * EPS1 * iv.sqrt(2) / 18)))
    TU = T + t3a + T4 + T5 + T6
    tiny["arrivals_first_horizon"] = lam * (1 - 2 * LN2) * T
    tiny["arrivals_second_horizon"] = lam * (1 - 2 * LN2) * (T + t3a)
    ngrid = slog(TE1 / t0, upper=True) / iv.log(iv.mpf(9) / 8) + 2
    cm = min(H_A, H_D * iv.mpf(9) / 32)
    tiny["E1 arrival grid"] = slog(2 * ngrid, upper=True) - lam * cm * t0
    tiny["E1 empty floor"] = slog(lam / 4 * TE1, upper=True) - (
        Lany - 1 - many
    ) * iv.log(4)
    m_ = lam * TU
    k_ = N0 * ETAB / 2
    tiny["population ceiling"] = -(k_ * slog(k_ / m_) - k_ + m_)
    tiny["E2 empty floor"] = slog(lam / 4 * t3a, upper=True) - (La2 - 1 - ma2) * iv.log(
        4
    )
    tiny["E2 singleton floor"] = slog(Lb1 * deltaw(Lb1, X123) * t3a, upper=True) + (
        Lb1 - 1 - mb1
    ) * slog(rb2, upper=True)
    tiny["E3 empty floor"] = slog(lam / 4 * T4, upper=True) - (
        La34 - 1 - ma34
    ) * iv.log(4)
    tiny["E3 singleton floor"] = slog(Lb3 * deltaw(Lb3, X34) * T4, upper=True) + (
        Lb3 - 1 - mb3
    ) * slog(rb34, upper=True)
    lr3 = slog(r3, upper=True)
    tiny["E3 b2,b3 (a)"] = S(iv.log(2)) + M0 * lr3
    tiny["E3 b2,b3 (b)"] = (
        S(iv.log(2))
        + slog(2 * L3 * deltaw(L3, X34) * T4, upper=True)
        + (L3 - 1 - M0) * lr3
    )
    blo = S(iv.sqrt(1 - ETAB / 2), 1, 0)
    tiny["E4 annulus exit"] = S(-K["kapA"]) * (
        iv.mpf("0.5") - K["Vstart"]
    ) * blo + slog(1 + T5 * K["bbarA"], upper=True)
    q.update(
        T=T,
        t3a=t3a,
        X12=X12,
        X34=X34,
        X4=X4,
        TE1=TE1,
        Tn=Tn,
        t3=t3,
        TU=TU,
        T4=T4,
        T5=T5,
        T6=T6,
        Lany=Lany,
        many=many,
        Lb1=Lb1,
        mb1=mb1,
        La2=La2,
        ma2=ma2,
        La34=La34,
        ma34=ma34,
        Lb3=Lb3,
        mb3=mb3,
        r2=r2,
        rb2=rb2,
        rE2=rE2,
        rb34=rb34,
        r3=r3,
        V0=V0,
        phi0=phi0,
        d2X12=X12 * d2,
        e0=e0,
    )
    return (ok, tiny, q)
