"""Generator bounds and the E3 sublevel bisection (Appendix B)."""

import math
import sympy as sp
from mpmath import iv
from protocol import lms_allowed

x, y, z, t, e = sp.symbols("x y z t epsilon", positive=True)
D0 = (2 - x * (y + z), x * z - y**2, x * y - z**2)
F = 2 * (x - 1) ** 2 / x + (y - 1) ** 2 + (z - 1) ** 2 + x * (y - z) ** 2 / (y * z)
ident = sp.simplify(sum(((1 - 1 / u) * D for u, D in zip((x, y, z), D0))) + F)
assert ident == 0
dec = sp.simplify(
    F
    - ((x - 1) ** 2 + (y - 1) ** 2 + (z - 1) ** 2)
    - ((x - 1) ** 2 * (2 - x) / x + x * (y - z) ** 2 / (y * z))
)
assert dec == 0
assert sp.diff(t - sp.log(1 + t), t, 2).equals(1 / (1 + t) ** 2)
BG = [0, 2, 4]
HOLD = [1, 3, 5]
NONCLUB = [0, 1, 2, 3, 4, 5]
COORD = {0: 0, 2: 1, 4: 2}
NM = {0: "∅", 1: "{1}", 2: "{2}", 3: "{12}", 4: "{3}", 5: "{13}", 6: "{23}"}
FO = {
    (S, xx): {j: sp.Rational(1, len(A)) for j in A}
    for S in range(7)
    for xx in NONCLUB
    for A in [lms_allowed(S, (6, 6, xx), 3)]
}


def effect(S, j):
    d = [0, 0, 0]
    d[COORD[S]] -= 1
    T = S | 1 << j
    if T in COORD:
        d[COORD[T]] += 1
    return tuple(d)


TRANS = [(S, j) for S in BG for j in range(3) if not S >> j & 1]
IDEAL = {(S, j): [(xx, FO[S, xx][j]) for xx in BG if j in FO[S, xx]] for S, j in TRANS}
cH = {}
for S in BG:
    for i in range(3):
        cH[S, i] = max(
            (
                sum(
                    (
                        FO[S, xx].get(j, 0)
                        for j in range(3)
                        if (S, j) in TRANS and effect(S, j)[i] != 0
                    )
                )
                for xx in HOLD
            )
        )
U_ = {0: x, 2: y, 4: z}
Dchk = [0, 0, 0]
for (S, j), v in IDEAL.items():
    for xx, w in v:
        for i in range(3):
            Dchk[i] += effect(S, j)[i] * w * U_[S] * U_[xx]
Dchk[0] += 2
assert all((sp.expand(Dchk[i] - D0[i]) == 0 for i in range(3)))
FOs = FO
FO = {k: {j: float(w) for j, w in v.items()} for k, v in FOs.items()}
IDEAL = {k: [(xx, float(w)) for xx, w in v] for k, v in IDEAL.items()}
cH = {k: float(v) for k, v in cH.items()}


def coeffs(eps, eps1, kappa, p, lam, U, mu, M=iv, thhi=None):
    one = M.mpf(1) if M is iv else 1.0
    eps = M.mpf(eps) if M is iv else eps
    eps1 = M.mpf(eps1) if M is iv else eps1
    lam = one * lam
    U = one * U
    mu = one * mu
    kappa = one * kappa
    thhi = (M.sqrt(2 * one) if M is iv else math.sqrt(2)) if thhi is None else thhi
    ub = 1 + eps
    ux = {0: ub, 2: ub, 4: ub}
    ht = eps1
    xi = 3 * (1 + eps) + eps1
    n1 = lam * p**2 / (6 * mu)
    q = lam * p / (6 * mu)
    NN1 = 1 / (1 - n1)
    NN2 = 1 / ((1 - n1) * (1 - 2 * n1))
    NDr = n1 * NN1 + 2 * xi * q * NN2
    pi2 = lambda u: u * xi**2 * q * NN2
    seed = lambda S, u: U / (3 * mu) * u * p / (3 - bin(S).count("1"))

    def Rhat_S(S):
        u = ux[S]
        s_bg = sum((ux[xx] for xx in BG if FO[S, xx]))
        s_h = ht if any((FO[S, xx] for xx in HOLD)) else 0
        return u * (s_bg + s_h) * NN1 + pi2(u) + U / (3 * mu) * u * p

    R = {S: Rhat_S(S) for S in BG}
    R02 = ux[0] * (ux[4] + ht / 2) * NN1 + pi2(ux[0]) + seed(0, ux[0])
    R03 = ux[0] * (ux[2] + ht / 2) * NN1 + pi2(ux[0]) + seed(0, ux[0])
    ebar = []
    for i in range(3):
        s = 0
        for S in BG:
            u = ux[S]
            touch = [(S2, j) for S2, j in TRANS if S2 == S and effect(S, j)[i] != 0]
            if not touch:
                continue
            for _, j in touch:
                for xx, w in IDEAL[S, j]:
                    s += w * (u * ux[xx] * NDr + (u * p * NN1 if xx == S else 0))
                s += seed(S, u)
            s += cH[S, i] * u * ht * NN1 + pi2(u)
        ebar.append(s)
    enorm = M.sqrt(ebar[0] ** 2 + ebar[1] ** 2 + ebar[2] ** 2)
    jb = p / (2 * (1 - eps) * (1 - eps - p))
    bd = q / 2 * NN1
    dl = n1 / 2 * NN1
    Dh = (
        ht * NN1**2 / 2
        + U / (6 * mu) * p * NN1
        + ht * xi * q * NN1**2 / 2
        + ht * (U / (6 * mu)) * n1 * NN1
    )
    eA = q / 2 * (3 * eps + p) + 1.5 * (q / 2) * (n1 / 2)
    gmax = eps / (1 - eps)
    omega = kappa * thhi * (2 * gmax + 2 * jb + eA)
    eom = M.exp(omega)
    A1 = enorm / (1 - eps) + M.sqrt(3 * one) * Dh
    A0 = 2 * (jb + eA) + jb * (2 * R[0] + R[2] + R[4]) + Dh * 1.5 * dl
    Wa = 4 + 3 * R[0]
    Wb2 = 3 * R02 + 2 * R[2]
    Wb3 = 3 * R03 + 2 * R[4]
    Wmax = M.mpf([0, max(Wa.b, Wb2.b, Wb3.b)]) if M is iv else max(Wa, Wb2, Wb3)
    A2 = eom / 2 * (Wmax / (1 - eps) ** 2 + 6 * Dh * bd)
    A02 = (
        eom
        / 2
        * (
            4 * (jb + eA) ** 2
            + 12 * jb**2 * R[0]
            + 2 * jb**2 * (R[2] + R[4])
            + 4.5 * Dh * bd * dl**2
        )
    )
    Qh = (
        (2 * gmax + 2 * jb) * (R[0] + R[2] + R[4])
        + 2 * (gmax + jb + eA)
        + Dh * (3 * eps + 1.5 * dl)
    )
    return dict(
        A1=A1,
        A0=A0,
        A2=A2,
        A02=A02,
        omega=omega,
        Qh=Qh,
        ebar=ebar,
        enorm=enorm,
        Dh=Dh,
        jb=jb,
        eA=eA,
        R=R,
        thhi=thhi,
    )


def bracket(d, k, kappa):
    return (
        -(d**2)
        + k["A1"] * d
        + k["A0"]
        + kappa * k["thhi"] * (k["A2"] * d**2 + k["A02"])
    )


def slope(d, k, kappa):
    return -2 * (1 - kappa * k["thhi"] * k["A2"]) * d + k["A1"]


def coeffs_g(ulo, uhi, hmax, kappa, p, lam, U, mu, M=iv, thhi=None):
    one = M.mpf(1) if M is iv else 1.0
    ulo = one * ulo
    uhi = one * uhi
    hmax = one * hmax
    lam = one * lam
    U = one * U
    mu = one * mu
    kappa = one * kappa
    thhi = (M.sqrt(2 * one) if M is iv else math.sqrt(2)) if thhi is None else thhi
    ux = {0: uhi, 2: uhi, 4: uhi}
    ht = hmax
    xi = 3 * uhi + hmax
    n1 = lam * p**2 / (6 * mu)
    q = lam * p / (6 * mu)
    NN1 = 1 / (1 - n1)
    NN2 = 1 / ((1 - n1) * (1 - 2 * n1))
    NDr = n1 * NN1 + 2 * xi * q * NN2
    pi2 = lambda u: u * xi**2 * q * NN2
    seed = lambda S, u: U / (3 * mu) * u * p / (3 - bin(S).count("1"))

    def Rhat_S(S):
        u = ux[S]
        s_bg = sum((ux[xx] for xx in BG if FO[S, xx]))
        return u * (s_bg + ht) * NN1 + pi2(u) + U / (3 * mu) * u * p

    R = {S: Rhat_S(S) for S in BG}
    R02 = ux[0] * (ux[4] + ht / 2) * NN1 + pi2(ux[0]) + seed(0, ux[0])
    R03 = ux[0] * (ux[2] + ht / 2) * NN1 + pi2(ux[0]) + seed(0, ux[0])
    ebar = []
    for i in range(3):
        s = 0
        for S in BG:
            u = ux[S]
            touch = [j for S2, j in TRANS if S2 == S and effect(S, j)[i] != 0]
            if not touch:
                continue
            for j in touch:
                for xx, w in IDEAL[S, j]:
                    s += w * (u * ux[xx] * NDr + (u * p * NN1 if xx == S else 0))
                s += seed(S, u)
            s += cH[S, i] * u * ht * NN1 + pi2(u)
        ebar.append(s)
    enorm = M.sqrt(ebar[0] ** 2 + ebar[1] ** 2 + ebar[2] ** 2)
    dmax = M.sqrt(3 * one) * (
        M.mpf([0, max((1 - ulo).b, (uhi - 1).b)]) if M is iv else max(1 - ulo, uhi - 1)
    )
    jb = p / (2 * ulo * (ulo - p))
    bd = q / 2 * NN1
    dl = n1 / 2 * NN1
    Dh = (
        ht * NN1**2 / 2
        + U / (6 * mu) * p * NN1
        + ht * xi * q * NN1**2 / 2
        + ht * (U / (6 * mu)) * n1 * NN1
    )
    eA = q / 2 * (M.sqrt(3 * one) * dmax + p) + 1.5 * (q / 2) * (n1 / 2)
    gmax = (
        M.mpf([0, max((1 / ulo - 1).b, (1 - 1 / uhi).b)])
        if M is iv
        else max(1 / ulo - 1, 1 - 1 / uhi)
    )
    omega = kappa * thhi * (2 * gmax + 2 * jb + eA)
    eom = M.exp(omega)
    A1 = enorm / ulo + M.sqrt(3 * one) * Dh
    A0 = 2 * (jb + eA) + jb * (2 * R[0] + R[2] + R[4]) + Dh * 1.5 * dl
    Wa = 4 + 3 * R[0]
    Wb2 = 3 * R02 + 2 * R[2]
    Wb3 = 3 * R03 + 2 * R[4]
    Wmax = M.mpf([0, max(Wa.b, Wb2.b, Wb3.b)]) if M is iv else max(Wa, Wb2, Wb3)
    A2 = eom / 2 * (Wmax / ulo**2 + 6 * Dh * bd)
    A02 = (
        eom
        / 2
        * (
            4 * (jb + eA) ** 2
            + 12 * jb**2 * R[0]
            + 2 * jb**2 * (R[2] + R[4])
            + 4.5 * Dh * bd * dl**2
        )
    )
    Qh = (
        (2 * gmax + 2 * jb) * (R[0] + R[2] + R[4])
        + 2 * (gmax + jb + eA)
        + Dh * (M.sqrt(3 * one) * dmax + 1.5 * dl)
    )
    cF = min(one, 2 / uhi) if M is not iv else iv.mpf(1) if uhi.b <= 2 else 2 / uhi
    return dict(A1=A1, A0=A0, A2=A2, A02=A02, omega=omega, Qh=Qh, thhi=thhi, cF=cF)


def comps(N, lam, U, mu, th, eps, eps1, M=math):
    beta = M.sqrt(lam * N / (6 * mu))
    xi = 3 * (1 + eps) + eps1
    nu = xi * beta / (N - 2)
    Gam = 2 * (1 - eps) * (1 - nu) ** 2 * (1 - M.exp(-th)) - (M.exp(th) - 1) * (
        N / (N - 1)
    ) * (1 + eps + eps1 + xi**2 * beta / (N - 1))
    s0 = (iv.mpf(4) / 3 if M is iv else 4 / 3) * (1 - eps) * (1 - M.exp(-th)) * U
    Lam = (
        3 * lam
        - (1 - nu) ** 2 * 2 * (1 - eps) ** 2 * lam
        + 6 * mu * (1 + eps) * beta / (N - 1)
    )
    c3 = 3 * mu * (1 - nu) ** 3
    return dict(beta=beta, nu=nu, Gam=Gam, s0=s0, Lam=Lam, c3=c3)


def Bound(N, H, lam, U, mu, th, C, eps, eps1, M=math):
    k = comps(N, lam, U, mu, th, eps, eps1, M)
    L1 = C * (k["Lam"] - k["c3"] * H)
    L2 = M.exp(-th * H) * (
        lam + (M.exp(th) - 1) * U * H - k["beta"] * (k["s0"] + 3 * mu * k["Gam"] * H)
    )
    return L1 + L2


def conds(N, lam, U, mu, th, C, eps, eps1, M=math):
    k = comps(N, lam, U, mu, th, eps, eps1, M)
    H1 = (k["Lam"] + 1) / k["c3"]

    def le(x, y):
        d = x - y
        return d.b <= 0 if M is iv else d <= 0

    c = []
    c.append(le(k["nu"], 0.5))
    c.append(le(-k["Gam"], 0) and (not le(k["Gam"], 0)))
    c.append(le(lam, k["s0"] * k["beta"]))
    c.append(le((M.exp(th) - 1) * U, 3 * mu * k["beta"] * k["Gam"]))
    Hbar = int(math.floor(float(H1.b) if M is iv else H1))
    for H in range(0, Hbar + 1):
        lhs = C * k["Lam"] + M.exp(-th * H) * (
            lam
            + (M.exp(th) - 1) * U * H
            - k["beta"] * (k["s0"] + 3 * mu * k["Gam"] * H)
        )
        c.append(le(lhs, -C))
    return (all((bool(x) for x in c)), H1, k)


def p22s(etaXp, etaB, eps0, m0, p0=0.001, lam=20, U=1, mu=1):
    one = iv.mpf(1)
    etaB = one * etaB
    etap = one * etaXp
    eps0 = one * eps0
    m0 = one * m0
    nlo = 1 / (1 + etaB / 2)
    nhi = 1 / (1 - etaB / 2)
    dnu = nhi - 1
    p = iv.mpf([0, p0])
    n1max = lam * p**2 / (6 * mu) * nhi
    NN1 = 1 / (1 - n1max)
    NN2 = 1 / ((1 - n1max) * (1 - 2 * n1max))
    e0p = eps0 / (1 - eps0)
    zeta = n1max * NN1 + 2 * etap * NN2 + NN1 / m0
    r = m0 / (m0 - 1)
    cFc = nlo - nhi * (3 * zeta + NN1 / (2 * (m0 - 1))) - dnu - 1 / m0
    cW = nhi * (
        2 * zeta
        + 3 * e0p * NN1 * r
        + 3 * etap * (1 + e0p) * NN2 * r
        + 2 * NN1 / (m0 - 1)
    )
    c0 = (
        6 * dnu
        + 4 * nhi * zeta
        + 3 * nhi * r * (2.5 * e0p * NN1 + 2.5 * etap * e0p * NN2 + U / (3 * mu) * p)
        + 4 / m0
    )
    net = cFc - cW / 2
    Kmin = ((5 * cW + c0) / (net - one / 4) + 10) / 2 if net.a > 0.25 else None
    return (cFc, cW, c0, Kmin)


def Fiv(x, y, z):
    return (
        2 * (x - 1) ** 2 / x + (y - 1) ** 2 + (z - 1) ** 2 + x * (y - z) ** 2 / (y * z)
    )


def Viv(x, y, z):
    return x - 1 - iv.log(x) + (y - 1 - iv.log(y)) + (z - 1 - iv.log(z))


def F_cert(Vb, K, target, delta=0.05, minw=0.0001, maxcells=2000000):
    stack = [((delta, K), (delta, K), (delta, K))]
    n = 0
    while stack:
        box = stack.pop()
        n += 1
        if n > maxcells:
            return (False, n)
        X, Y, Z = (iv.mpf(list(b)) for b in box)
        if (X + Y + Z).a > K:
            continue
        if Viv(X, Y, Z).b < Vb:
            continue
        if Fiv(X, Y, Z).a >= target:
            continue
        w = [b[1] - b[0] for b in box]
        i = w.index(max(w))
        if w[i] < minw:
            return (False, n)
        m = (box[i][0] + box[i][1]) / 2
        b1 = list(box)
        b2 = list(box)
        b1[i] = (box[i][0], m)
        b2[i] = (m, box[i][1])
        stack += [tuple(b1), tuple(b2)]
    return (True, n)
