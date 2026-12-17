"""Nikulin triples (r, a, delta) of non-symplectic involutions on K3 surfaces."""

def lattice_exists(r, a, delta, sig):
    """Nikulin's existence conditions for an even 2-elementary lattice
    of rank r, length a, parity delta and signature difference sig = t_+ - t_-."""
    if not (0 <= a <= r) or (r - a) % 2:
        return False
    s = sig % 8
    if delta == 0 and sig % 4 != 0:
        return False
    if a == 0 and (delta != 0 or s != 0):
        return False
    if a == 1 and s not in (1, 7):
        return False
    if a == 2 and s == 4 and delta != 0:
        return False
    if delta == 0 and a == r and s != 0:
        return False
    return True

def triples():
    out = []
    for r in range(1, 21):
        for a in range(0, 23):
            for d in (0, 1):
                if a > 22 - r:
                    continue
                # invariant lattice S: signature (1, r-1); complement: (2, 20-r)
                if lattice_exists(r, a, d, 2 - r) and lattice_exists(22 - r, a, d, r - 18):
                    out.append((r, a, d))
    return out

if __name__ == "__main__":
    t = triples()
    print(len(t), "triples;", len({(r, a) for r, a, d in t}), "pairs (r,a)")
