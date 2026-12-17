"""Hodge numbers of K3 towers (iterated Borcea-Voisin / Cynk-Hulek construction)
and of the Fermat ladder X_n in P^{n+1}.  Exact integer arithmetic only."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb
from nikulin import triples

def mul(A, B):
    C = defaultdict(int)
    for (p, q), x in A.items():
        for (s, t), y in B.items():
            C[(p + s, q + t)] += x * y
    return {k: v for k, v in C.items() if v}

def add(A, B):
    C = defaultdict(int, A)
    for k, v in B.items():
        C[k] += v
    return {k: v for k, v in C.items() if v}

UV = {(1, 1): 1}

def elliptic():
    return dict(n=1, Pp={(0, 0): 1, (1, 1): 1}, Pm={(1, 0): 1, (0, 1): 1},
                Q={(0, 0): 4}, name="E")

def k3(r, a):
    if (r, a) == (10, 10):
        raise ValueError("free involution (Enriques quotient) excluded")
    Pp = {(0, 0): 1, (1, 1): r, (2, 2): 1}
    Pm = {(2, 0): 1, (0, 2): 1}
    if 20 - r:
        Pm[(1, 1)] = 20 - r
    if (r, a) == (10, 8):          # two elliptic curves
        Q = {(0, 0): 2, (1, 0): 2, (0, 1): 2, (1, 1): 2}
    else:
        g, k = (22 - r - a) // 2, (r - a) // 2
        Q = {(0, 0): k + 1, (1, 1): k + 1}
        if g:
            Q[(1, 0)] = g
            Q[(0, 1)] = g
    return dict(n=2, Pp=Pp, Pm=Pm, Q=Q, name=f"S({r},{a})")

def combine(X, Y):
    return dict(n=X["n"] + Y["n"],
                Pp=add(mul(X["Pp"], Y["Pp"]), mul(UV, mul(X["Q"], Y["Q"]))),
                Pm=mul(X["Pm"], Y["Pm"]),
                Q=add(mul(X["Q"], Y["Pp"]), mul(X["Pp"], Y["Q"])),
                name=X["name"] + "*" + Y["name"])

def tower(factors):
    X = factors[0]
    for Y in factors[1:]:
        X = combine(X, Y)
    return X

def hodge(X):
    return add(X["Pp"], X["Pm"])

def euler(H):
    return sum((-1) ** (p + q) * v for (p, q), v in H.items())

def mirror(H, n):
    return {(n - p, q): v for (p, q), v in H.items()}

def is_cy(H, n):
    """h^{p,0} = 0 for 0<p<n, h^{0,0} = h^{n,0} = 1, Hodge symmetries."""
    ok = all(H.get((p, 0), 0) == (1 if p in (0, n) else 0) for p in range(n + 1))
    ok &= all(H.get((p, q), 0) == H.get((q, p), 0) == H.get((n - p, n - q), 0) for (p, q) in H)
    return ok

def fermat_hodge(n):
    """Hodge numbers h^{n-q,q} of the middle cohomology of the degree-(n+2) hypersurface
    in P^{n+1} (Griffiths residues / Fermat count); returns list indexed by q, primitive part."""
    d, N = n + 2, n + 2
    poly = [0] * (N * (d - 1) + 1)
    base = [0] + [1] * (d - 1)             # x + ... + x^{d-1}
    cur = [1]
    for _ in range(N):
        new = [0] * (len(cur) + d - 1)
        for i, c in enumerate(cur):
            if c:
                for j in range(1, d):
                    new[i + j] += c
        cur = new
    return [cur[d * (q + 1)] if d * (q + 1) < len(cur) else 0 for q in range(n + 1)]

def fermat_euler(n):
    d = n + 2
    return ((1 - d) ** (n + 2) - 1) // d + n + 2

if __name__ == "__main__":
    E = elliptic()
    # checks against the literature
    for r, a, dl in [(1, 1, 1), (10, 8, 0), (20, 2, 1)]:
        X = combine(k3(r, a), E); H = hodge(X)
        print("BV", (r, a), "h11", H[(1, 1)], "h21", H[(2, 1)], "chi", euler(H), "expected",
              5 + 3 * r - 2 * a, 65 - 3 * r - 2 * a)
    for n in range(1, 7):
        H = hodge(tower([E] * n))
        print("E^%d" % n, "chi", euler(H), "Cynk-Hulek", (6 ** n + 3 * (-2) ** n) // 2,
              "h11", H.get((1, 1)), "h^{n-1,1}", H.get((n - 1, 1)))
    for n in range(1, 8):
        hp = fermat_hodge(n)
        chi = (n + 1) + (-1) ** n * (sum(hp) + (1 if n % 2 == 0 else 0))
        print("Fermat n=%d" % n, hp[:4], "chi", chi, fermat_euler(n))
