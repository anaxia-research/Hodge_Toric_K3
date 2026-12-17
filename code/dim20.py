"""Tables for K3 towers in dimensions >= 20 and checks of the closed formulas."""
import random, json
from math import comb
from towers import elliptic, k3, combine, tower, hodge, euler, is_cy, mirror, fermat_hodge, fermat_euler
from nikulin import triples

E = elliptic()
pairs = sorted({(r, a) for r, a, d in triples()} - {(10, 10)})
print("K3 involution types used:", len(pairs))

def data(F):
    """(rho, sigma, N, G, n): uv-coefficient of P+, u^{n-1}v-coefficient of P-, const term of Q, top-u term of Q."""
    n = F["n"]
    return (F["Pp"].get((1, 1), 0), F["Pm"].get((n - 1, 1), 0), F["Q"].get((0, 0), 0),
            F["Q"].get((n - 1, 0), 0), n)

def predicted(factors):
    D = [data(F) for F in factors]
    rho = sum(d[0] for d in D); sig = sum(d[1] for d in D)
    N = [d[2] for d in D]
    e2 = (sum(N) ** 2 - sum(x * x for x in N)) // 2
    h11 = rho + e2
    hn = sig + (D[0][3] * D[1][3] if len(D) == 2 else 0)
    # Euler closed formula
    import functools
    ep = [(F, ) for F in factors]
    def ev(P): return sum((-1) ** (p + q) * v for (p, q), v in P.items())
    A = 1; B = 1; C = 1
    for F in factors:
        A *= ev(F["Pp"]) + ev(F["Q"]); B *= ev(F["Pp"]) - ev(F["Q"]); C *= ev(F["Pm"])
    chi = (A + B) // 2 + C
    return h11, hn, chi

random.seed(1)
bad = 0
for trial in range(300):
    m = random.randint(3, 7)
    fs = [random.choice([E] + [k3(*p) for p in pairs]) for _ in range(m)]
    X = tower(fs); H = hodge(X); n = X["n"]
    ok = is_cy(H, n) and predicted(fs) == (H.get((1, 1), 0), H.get((n - 1, 1), 0), euler(H))
    bad += not ok
print("random towers checked: 300, failures:", bad)

# homogeneous towers in dimension 20
rows = []
for (r, a) in pairs:
    X = tower([k3(r, a)] * 10); H = hodge(X)
    assert is_cy(H, 20)
    rows.append((r, a, H.get((1, 1), 0), H.get((19, 1), 0), H.get((2, 1), 0), euler(H)))
X = tower([E] * 20); H = hodge(X); assert is_cy(H, 20)
rowE = (H.get((1, 1), 0), H.get((19, 1), 0), H.get((2, 1), 0), euler(H))
json.dump(dict(rows=rows, E20=rowE), open("dim20_homogeneous.json", "w"))
print("E^20:", rowE)
for r in rows[:5] + rows[-3:]:
    print(r)

# distinct (h11, h^{19,1}) over all towers of dimension 20 (DP on invariants)
fac = [(1, 1, 4, 1)] + [(data(k3(*p))[0], data(k3(*p))[1], data(k3(*p))[2], 2) for p in pairs]
def distinct_pairs(n):
    states = {(0, 0, 0, 0, 0)}  # (dim, rho, sigma, sumN, sumN2) multiset via ordered types
    # build multisets type by type
    for (rho, sig, N, dim) in fac:
        new = set()
        for s in states:
            c = 0
            cur = s
            while cur[0] <= n:
                new.add(cur)
                cur = (cur[0] + dim, cur[1] + rho, cur[2] + sig, cur[3] + N, cur[4] + N * N)
        states = new
    out = set()
    for (d, rho, sig, S1, S2) in states:
        if d == n:
            out.add((rho + (S1 * S1 - S2) // 2, sig))
    return out
for n in (20, 21, 22, 24):
    P = distinct_pairs(n)
    h11s = [p[0] for p in P]; hns = [p[1] for p in P]
    print("dim", n, "distinct (h11,h^{n-1,1}) pairs:", len(P), "h11 range", min(h11s), max(h11s),
          "h^{n-1,1} range", min(hns), max(hns))
