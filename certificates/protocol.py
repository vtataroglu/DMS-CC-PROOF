"""Local mode suppression for an ordered sample of peers."""


def lms_allowed(S, samples, m):
    z = [sum((b >> i & 1 for b in samples)) for i in range(m)]
    zmax = max(z) if z else 0
    Ms = {i for i in range(m) if z[i] == zmax and z[i] > 1}
    D = set() if len(Ms) == m else Ms
    union = 0
    for b in samples:
        union |= b
    return [i for i in range(m) if union >> i & 1 and (not S >> i & 1) and (i not in D)]
