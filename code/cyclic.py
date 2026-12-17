"""Exact checks for the cyclic iteration of K3 towers.

1. Factorisation over Z of the Hodge vectors (A, B, C) = (P+ + sQ, P+ - sQ, P-) of the 64 base
   pairs, after the substitution u = x^2, v = y^2, s = xy into Z[x, y]; rank of the exponent
   matrix and its integer relations (the Calabi-Yau group is free of rank 63, with the single
   relation h(S(18,4)) = h(E)^2).
2. The Betti formula b = (eA + eB)/2 + eC against full Hodge polynomials of random towers,
   and the growth bound b < 2 eA <= 2 (2 sqrt 11)^n.
3. Betti numbers of elliptic towers and of towers of S(18,0); diagonals of E^n.
4. The Gaussian approximation of the central Hodge number of E^n.

Run from the code/ folder: python3 cyclic.py   (needs SymPy)
"""
import math
import random
from math import comb

import sympy as sp

from nikulin import triples
from towers import elliptic, k3, tower, hodge

x, y = sp.symbols("x y")
u, v, s = x**2, y**2, x * y
pairs = sorted({(r, a) for r, a, d in triples()} - {(10, 10)})
assert len(pairs) == 63


def vector(name):
    if name == "E":
        Pp, Pm, Q = 1 + u * v, u + v, sp.Integer(4)
    else:
        r, a = name
        Pp, Pm = 1 + r * u * v + u**2 * v**2, u**2 + v**2 + (20 - r) * u * v
        if (r, a) == (10, 8):
            Q = 2 * (1 + u + v + u * v)
        else:
            g, k = (22 - r - a) // 2, (r - a) // 2
            Q = (k + 1) * (1 + u * v) + g * (u + v)
    return [sp.expand(Pp + s * Q), sp.expand(Pp - s * Q), sp.expand(Pm)]


def group_rank():
    names = ["E"] + pairs
    rows = []
    for nm in names:
        row = {}
        for comp, f in enumerate(vector(nm)):
            c, fl = sp.factor_list(f, x, y)
            assert c > 0
            for p, e in sp.factorint(c).items():
                row[(comp, sp.Integer(p))] = row.get((comp, sp.Integer(p)), 0) + e
            for g, e in fl:
                key = (comp, sp.expand(g))
                row[key] = row.get(key, 0) + e
        rows.append(row)
    keys = sorted({k for r in rows for k in r}, key=str)
    M = sp.Matrix([[r.get(k, 0) for k in keys] for r in rows])
    print("generators", M.rows, "irreducible factors (by component)", len(keys), "rank", M.rank())
    for n in M.T.nullspace():
        n = n * sp.ilcm(*[t.q for t in n])
        print("relation:", {str(names[i]): int(n[i]) for i in range(len(n)) if n[i] != 0})
    # A(S(r,a)) irreducible for (r,a) != (18,4)
    for nm in pairs:
        if nm == (18, 4):
            continue
        c, fl = sp.factor_list(vector(nm)[0], x, y)
        assert c == 1 and len(fl) == 1 and fl[0][1] == 1, nm
    print("A(S(r,a)) irreducible for all 62 pairs (r,a) != (18,4)")


def betti_values(nm):
    if nm == "E":
        return 6, -2, 2
    r, a = nm
    return r + 26 - 2 * a, r + 2 * a - 22, 22 - r


def betti_checks():
    random.seed(1)
    for _ in range(300):
        fs = [random.choice(["E"] + pairs) for _ in range(random.randint(1, 6))]
        X = tower([elliptic() if f == "E" else k3(*f) for f in fs])
        b = sum(hodge(X).values())
        A = math.prod(betti_values(f)[0] for f in fs)
        B = math.prod(betti_values(f)[1] for f in fs)
        C = math.prod(betti_values(f)[2] for f in fs)
        assert 2 * b == A + B + 2 * C and b < 2 * A and A * A <= 44 ** X["n"]
    print("Betti formula and growth bound checked on 300 random towers")


def elliptic_checks():
    def bE(n):
        return (6**n + (-2) ** n) // 2 + 2**n

    for n in range(1, 13):
        X = tower([elliptic()] * n)
        assert sum(hodge(X).values()) == bE(n)
    for k in range(1, 30):
        assert bE(2 * k) == 6 * bE(2 * k - 1)
        assert bE(2 * k + 1) == 6 * bE(2 * k) - 2 ** (2 * k + 3)
    for m in range(1, 6):
        X = tower([k3(18, 0)] * m)
        assert 2 * sum(hodge(X).values()) == 44**m + (-4) ** m + 2 * 4**m
    for n in range(1, 7):
        H = hodge(tower([elliptic()] * n))
        print(n, [H.get((p, p), 0) for p in range(n + 1)])
    print("b(E^20) =", bE(20), " b(S(18,0)^10) =", (44**10 + 4**10) // 2 + 4**10)


def gaussian_checks():
    def c(k, n):
        return sum(
            math.factorial(n) // (math.factorial(i) * math.factorial(k - 2 * i) * math.factorial(n - k + i))
            * 4 ** (k - 2 * i)
            for i in range(k // 2 + 1)
            if n - k + i >= 0
        )

    for n in (20, 40, 100):
        exact = c(n, n) + comb(n, n // 2)
        approx = 6**n * math.sqrt(3 / (2 * math.pi * n))
        print("n =", n, "central h^{p,p} =", exact, "ratio to Gaussian", round(exact / approx, 6))


if __name__ == "__main__":
    group_rank()
    betti_checks()
    elliptic_checks()
    gaussian_checks()
