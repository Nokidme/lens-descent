"""Principle 4 (B.8) tested in the groupoid model; coefficients = vector spaces over F_p.

Context J = BG with G = Z/2.  A J-dependent linear type is a representation V.

  shape, on the fibre     : coinvariants  V_G = coker(sigma - 1)
                            (the left adjoint Pi of the bundle-level string Pi -| Disc -| Gamma)
  exponential, fibrewise  : !V = k[U V], the free vector space on the underlying set of V,
                            with G permuting the basis

The script compares  shape(!V) = k[U V]_G  with  !(shape V) = k[U (V_G)]  by dimension.
They agree for the trivial representation and differ for the sign representation,
so shape and the exponential do not commute in this model.

Run:  python3 principle4.py
"""
import itertools


def rank_mod(M, p):
    M = [row[:] for row in M]
    rows, cols = len(M), len(M[0]) if M else 0
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r


def coinvariant_dim(sigma, p):
    n = len(sigma)
    M = [[(sigma[i][j] - (1 if i == j else 0)) % p for j in range(n)] for i in range(n)]
    return n - rank_mod(M, p)


def test(p, sigma, label):
    n = len(sigma)
    points = list(itertools.product(range(p), repeat=n))  # U V
    idx = {v: i for i, v in enumerate(points)}

    def act(v):
        return tuple(sum(sigma[i][j] * v[j] for j in range(n)) % p for i in range(n))

    N = len(points)
    P = [[0] * N for _ in range(N)]  # G acting on k[U V]
    for v in points:
        P[idx[act(v)]][idx[v]] = 1
    shape_bang = coinvariant_dim(P, p)  # dim k[U V]_G
    orbits = len({frozenset({v, act(v)}) for v in points})
    assert shape_bang == orbits  # coinvariants of a permutation module = free on the orbits
    bang_shape = p ** coinvariant_dim(sigma, p)  # dim k[U (V_G)]
    verdict = "agree" if shape_bang == bang_shape else "DIFFER"
    print(f"p={p} {label:>8}: dim shape(!V) = {shape_bang}, dim !(shape V) = {bang_shape}  {verdict}")


if __name__ == "__main__":
    for p in (3, 5, 7):
        test(p, [[1]], "trivial")
        test(p, [[p - 1]], "sign")
    test(3, [[0, 1], [1, 0]], "swap")
