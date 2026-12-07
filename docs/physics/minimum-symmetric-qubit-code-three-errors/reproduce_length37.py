"""Exact reconstruction of the Lean witness and its one-site shortening test.

Python 3 and SymPy. No external data. Integer coordinates encode R + S*i*sqrt(D).
The generation uses transvectants, but the Gram test needs only the coefficients.
"""
from itertools import product
from math import comb

import sympy as sp

X, Y = sp.symbols("x y")
D = 192763 * 186925 - 159820**2


def transvectant(f, g, order):
    return sp.expand(sum((-1)**k * comb(order, k)
                         * sp.diff(f, X, order-k, Y, k)
                         * sp.diff(g, X, k, Y, order-k)
                         for k in range(order + 1)))


def primitive(form):
    return sp.Poly(form, X, Y).primitive()[1].as_expr()


def amplitudes(forms):
    polys = [sp.Poly(form, X, Y) for form in forms]
    content = sp.gcd_list([a for poly in polys for a in poly.coeffs()])
    return [{w: a / (content * comb(37, w)) for (_, w), a in poly.terms()}
            for poly in polys]


def make_witness():
    seeds = [X**7 + 7*X**2*Y**5, 7*X**5*Y**2 - Y**7]
    f = primitive(transvectant(*seeds, 1))
    h = primitive(transvectant(f, f, 2))
    t = primitive(transvectant(f, h, 1))
    c = amplitudes([u*t for u in seeds])
    d = amplitudes([transvectant(u, f, 1)*h for u in seeds])
    denominator = sp.ilcm(*(a.q for row in c+d for a in row.values()))
    result = [{w: (denominator*(186925*r + 159820*d[a][w]), denominator*d[a][w])
               for w, r in c[a].items()} for a in (0, 1)]
    content = sp.gcd_list([q for row in result for pair in row.values() for q in pair])
    return [{w: tuple(int(q/content) for q in pair) for w, pair in row.items()}
            for row in result]


def gram(code, idle, a, b, i, j):
    real = imag = 0
    for t in range(idle + 1):
        u, v = code[a].get(i+t, (0, 0))
        w, z = code[b].get(j+t, (0, 0))
        real += comb(idle, t) * (u*w + D*v*z)
        imag += comb(idle, t) * (u*z - v*w)
    return real, imag


def verify_existence(code):
    for i, j in product(range(7), repeat=2):
        diag = gram(code, 31, 0, 0, i, j)
        for a, b in product(range(2), repeat=2):
            assert gram(code, 31, a, b, i, j) == (diag if a == b else (0, 0))
    norm = 668847517205863658430287520000000000
    for a, b in product(range(2), repeat=2):
        assert gram(code, 37, a, b, 0, 0) == ((norm, 0) if a == b else (0, 0))
    print("Length 37: 196 Gram entries and both codeword norms/orthogonality verified.")


def verify_shortening(code):
    # Four spanning vectors after contracting one site. Logical a and removed bit r.
    basis = list(product(range(2), repeat=2))
    rows = []
    for i, j in product(range(7), repeat=2):
        row = [gram(code, 30, a, b, i+r, j+s) for a, r in basis for b, s in basis]
        # The right kernel contains all T tensor I_2 for traceless 2-by-2 T.
        for col in (0, 1):
            assert row[2][col] + row[7][col] == 0
            assert row[8][col] + row[13][col] == 0
            assert row[0][col]+row[5][col] == row[10][col]+row[15][col]
        rows.append(row)

    # The ring map i*sqrt(D) -> 1 (mod 53) certifies a nonzero exact minor.
    assert (-D) % 53 == 1
    indices = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 21]
    columns = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14]
    minor = sp.Matrix([[(sum(rows[i][j]) % 53) for j in columns] for i in indices])
    assert minor.det() % 53 == 34
    # Hence nullity = 3 and every nonzero kernel matrix has rank at least 2.
    # A code's off-diagonal logical marginal would supply a rank-one kernel matrix.
    print("Length 36: contraction-space matrix rank 13; certified minor = 34 mod 53.")


if __name__ == "__main__":
    witness = make_witness()
    verify_existence(witness)
    verify_shortening(witness)
