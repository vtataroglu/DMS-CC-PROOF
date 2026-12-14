"""Uniform W bounds with an explicit arrival-cap witness."""

from mpmath import iv


def _imin(a, b):
    return iv.mpf([min(a.a, b.a), min(a.b, b.b)])


def theorem_W_unif(
    N1,
    lam=20,
    U=1,
    mu=1,
    etaW="0.05",
    KW=10,
    eps0="1e-7",
    etaB="0.002",
    th1=1,
    th2="0.03",
    *,
    arrival_fraction
):
    I = iv.mpf
    N1 = I(N1)
    lam = I(lam)
    U = I(U)
    mu = I(mu)
    KW = I(KW)
    etaW = I(etaW)
    eps0 = I(eps0)
    etaB = I(etaB)
    tau = I(arrival_fraction)
    th1 = I(th1)
    th2 = I(th2)
    one = I(1)
    LN15i = iv.log(I(3) / 2)
    LN2i = iv.log(I(2))
    s_ = iv.sqrt(lam / (6 * mu))
    bb1 = s_ * iv.sqrt(N1)
    nhi = 1 + etaB / 2
    nlo = 1 - etaB / 2
    nu1 = (nhi * N1 - 1) / (nlo * N1 - 1)
    hbar = eps0 + eps0 * iv.sqrt(6 * nhi) / KW
    ok = {}
    xbar = etaW + tau
    xi = xbar / (nlo - 3 / N1)
    ok["xi < 1/4"] = xi.b < 0.25
    phi0 = (1 - xi) ** 2
    e2 = (1 + 2 * hbar) * xi + xi**2 / 3 + U / (3 * mu * KW * bb1)
    r2 = nu1 / phi0 * (one / 6 + I(7) / 6 * (hbar + e2) / (1 - hbar))
    ok["I-a: r2 < ln 1.5"] = r2.b < LN15i.a
    kbar = _imin(2 * U * LN2i / (3 * nhi), 3 * mu * phi0 * (LN15i - r2) / nhi)
    ok["I-a: k > 0"] = kbar.a > 0
    aI_c = I(6) / 7 * (1 - hbar) * KW * s_
    ca = 8 / (kbar * aI_c)
    aIb_c = (1 - hbar) * KW * s_ / I("2.2")
    inv_b = 7 / (aIb_c * iv.sqrt(N1))

    def lin(rho):
        return phi0 * (1 + rho) - nu1 * (1 + inv_b) * (
            rho + (1 + rho) * (hbar + e2) / (1 - hbar)
        )

    kap = (
        _imin(lin(one / 7), lin(I("1.2")))
        - phi0 * inv_b / 2
        - 2 * nhi * I("2.2") ** 2 / ((1 - hbar) ** 2 * KW**2)
    )
    gX = 3 * phi0 / nhi * ((1 - hbar) ** 2 / 8 - 1 / (2 * KW * bb1)) - 6 / KW**2
    ok["I-b: kappa_Phi > 0"] = kap.a > 0
    ok["II: g_X > 0"] = gX.a > 0
    if not (
        ok["I-b: kappa_Phi > 0"]
        and ok["II: g_X > 0"]
        and ok["I-a: k > 0"]
        and ok["xi < 1/4"]
    ):
        return (False, ok, {})
    cIb = (
        8
        * (iv.log(I("8.4")) + 24 / (aIb_c * iv.sqrt(N1)))
        * nhi
        / (3 * mu * aIb_c * kap)
    )
    cII = 8 / (mu * gX * KW * s_ * (1 - 1 / (KW * bb1)))
    cb = cIb + cII
    TW = lambda N: ca * iv.sqrt(N) * iv.log(xbar * N / 6 + 2) + cb * iv.sqrt(N)
    TW1 = TW(N1)
    c = dict(
        bb1=bb1,
        hbar=hbar,
        nu1=nu1,
        xbar=xbar,
        xi=xi,
        phi0=phi0,
        e2=e2,
        r2=r2,
        kbar=kbar,
        kap=kap,
        gX=gX,
        ca=ca,
        cb=cb,
        cIb=cIb,
        cII=cII,
        tau=tau,
        TW1=TW1,
    )
    ok["arrival cap consistency: 2 lam T_W(N1)/N1 <= tau"] = (
        2 * lam * TW1 / N1
    ).b <= tau.a
    ok["ln(xbar N1/6 + 2) >= 2 (T_W/N decreasing)"] = iv.log(xbar * N1 / 6 + 2).a >= 2
    ok["I-b: a_Ib(N1) >= 14"] = (aIb_c * iv.sqrt(N1)).a >= 14
    ok["K_W/sqrt(1-etaB/2) <= 100"] = (KW / iv.sqrt(nlo)).b <= 100
    ok["K_W beta0(N1) >= 100"] = (KW * bb1).a >= 100

    def lemR(cc, cp, th):
        aR_c = (1 - hbar) * KW * s_ / (1 + cp)
        ellR = 2 * nhi * (1 + cp) ** 2 / ((1 - hbar) ** 2 * KW**2)
        lhs = ellR * (iv.exp(th * cc) - 1) + nu1 * cp * (
            cp + (1 + cp) * (hbar + e2) / (1 - hbar)
        ) * (iv.exp(th) - 1)
        rhs = phi0 * cc * (1 - iv.exp(-th * (cc + 1)))
        cR = th * (cp - cc) * aR_c
        kk = th * (I(max(cc.b, 1)) + (cp - cc))
        return (lhs.b <= rhs.a, lhs, rhs, cR, kk)

    okR1, l1, r1, cR1, k1 = lemR(one / 7, one / 6, th1)
    okR2, l2, r2R, cR2, k2 = lemR(one, I("1.2"), th2)
    ok["R (c=1/7, theta=1)"] = okR1
    ok["R (c=1, theta=0.03)"] = okR2
    Rtot = lambda N: lam + U + mu * xbar * N
    tiny = {}
    tiny["arrivals"] = iv.exp(-(2 * LN2i - 1) * lam * TW1)
    m1 = lam * TW1
    k_ = etaB * N1 / 2
    ok["band: ln(k/m) > 1 (upper decreasing)"] = iv.log(k_ / m1).a > 1
    tiny["N upper band"] = iv.exp(-(k_ * iv.log(k_ / m1) - k_ + m1))
    for nm, cR, kk in (
        ("I-b lower exit (c=1/7)", cR1, k1),
        ("II lower exit (c=1)", cR2, k2),
    ):
        ok[nm + ": c_R sqrt(N1) >= 8 (decreasing)"] = (cR * iv.sqrt(N1)).a >= 8
        tiny[nm] = (2 + Rtot(N1) * TW1) * iv.exp(kk - cR * iv.sqrt(N1))
    ptiny = sum(tiny.values(), I(0))
    ok["total residual probability <= 1e-3"] = ptiny.b <= I("0.001").a
    pW = 1 - I(3) / 16 - ptiny
    c.update(
        l1=l1, r1=r1, l2=l2, r2R=r2R, cR1=cR1, cR2=cR2, tiny=tiny, ptiny=ptiny, pW=pW
    )
    return (all((bool(v) for v in ok.values())), ok, c)
