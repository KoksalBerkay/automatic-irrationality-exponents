"""Numerics for the base-8 Aurifeuillean separation (lean/AurifeuilleanSeparation.lean).

The sequence `seqA` is 0 except on the windows [m, 9m + 32), m = 32^L (L >= 1), where it repeats
eight times the word w_s = 4 2^{2s+1} 4^s 3^{s+1} 5^{2s+1} 3^s 4^s (s = m/8, length v = 8s + 4).

Usage:
  python3 experiments/aurifeuillean_separation.py identity      # exact checks for small s
  python3 experiments/aurifeuillean_separation.py exponents N   # real exponents (bases 8, 9, 10)
                                                                 # and the function-field exponent
"""
import math
import sys
from fractions import Fraction

from carry_control import _pgcd, bm_mod


def word(s):
    return [4] + [2] * (2 * s + 1) + [4] * s + [3] * s + [3] + [5] * (2 * s + 1) + [3] * s + [4] * s


def seq(N):
    a = [0] * N
    L = 1
    while 32 ** L < N:
        m = 32 ** L
        w = word(m // 8)
        for j in range(8 * len(w)):
            if m + j < N:
                a[m + j] = w[j % len(w)]
        L += 1
    return a


def identity(smax=12):
    """For each s: reduced denominator of the period value in base 8 versus the degree of the
    reduced polynomial denominator of w_s(z)/(1 - z^v)."""
    print("s  v   log8(real denominator)  deg(polynomial denominator)  excess (base-8 digits)")
    for s in range(1, smax + 1):
        w = word(s)
        v = len(w)
        W = int("".join(map(str, w)), 8)
        r = Fraction(W, 8 ** v - 1)
        T = 8 ** s
        assert r == Fraction(30 * T * T + 15 * T + 4, 7 * (8 * T * T + 4 * T + 1))
        coeffs = [Fraction(w[v - 1 - i]) for i in range(v)]
        G = _pgcd([Fraction(-1)] + [Fraction(0)] * (v - 1) + [Fraction(1)], coeffs)
        D = v - (len(G) - 1)
        lq = math.log(r.denominator, 8)
        print(f"{s:2d} {v:3d}  {lq:10.2f}              {D:5d}                      {D - lq:8.2f}")


def exponents(N):
    a = seq(N)
    for b in (8, 9, 10):
        X = 0
        for x in a:
            X = X * b + x
        x, y, p0, q0, p1, q1 = X, b ** N, 0, 1, 1, 0
        best = []
        while y:
            t = x // y
            x, y = y, x - t * y
            p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
            lq = math.log(q1)
            if lq > 0.45 * N * math.log(b):
                break
            if lq >= 20 * math.log(b) and y:
                best.append((round(1 + math.log((x // y) * q1 + q0) / lq, 3), round(lq / math.log(b), 1)))
        best.sort(reverse=True)
        print(f"base {b}: largest exponents (exponent, log_b q): {best[:3]}")
    M = min(N, 3000)
    J = bm_mod(a[:M])
    ff = sorted([(round(1 + d1 / d0, 3), d0) for d0, d1 in J if d0 >= 20 and d0 + d1 <= M], reverse=True)
    print(f"function field (first {M} terms): largest 1 + d_(j+1)/d_j (value, d_j): {ff[:3]}")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "identity"
    if mode == "identity":
        identity()
    else:
        exponents(int(sys.argv[2]) if len(sys.argv) > 2 else 20000)
