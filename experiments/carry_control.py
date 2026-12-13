"""Experiments for the carry-control program (notes/carry-control.md).

Usage:
  python3 carry_control.py heights M        # primitive heights of Q-convergents of classical automatic series
  python3 carry_control.py survey SEED M T  # real vs function-field exponents for random automatic sequences
  python3 carry_control.py repetition SEED M T   # function-field exponent vs affine-repetition exponent
  python3 carry_control.py complexity SEED M T   # p(n)/n against the function-field exponent
  python3 carry_control.py excess SEED M T       # integer-vs-polynomial gcd excess along repetitions

Function-field exponents are computed by Berlekamp-Massey modulo the prime 2^61 - 1; a jump of the
linear complexity profile modulo p bounds the jump over Q from above. Real exponents are read off
the continued fraction of the base-b value truncated to M digits (only convergents with
q^2 < b^(0.9 M) are used). Heights use exact rational Berlekamp-Massey. All numbers are empirical.
"""
import itertools, math, random, sys
from fractions import Fraction
from math import gcd

P = (1 << 61) - 1


def bm_mod(s):
    """Linear-complexity jumps (L_old, L_new) of s over F_P."""
    C, Bp, L, m, bb, jumps = [1], [1], 0, 1, 1, []
    for n, x in enumerate(s):
        d = x % P
        for i in range(1, L + 1):
            d = (d + C[i] * s[n - i]) % P
        if d == 0:
            m += 1
            continue
        T, coef = C[:], d * pow(bb, P - 2, P) % P
        C = C + [0] * (len(Bp) + m - len(C))
        for i, y in enumerate(Bp):
            C[i + m] = (C[i + m] - coef * y) % P
        if 2 * L <= n:
            jumps.append((L, n + 1 - L))
            L, Bp, bb, m = n + 1 - L, T, d, 1
        else:
            m += 1
    return jumps


def bm_exact(s):
    """Exact BM over Q; returns (L, connection polynomial, n) just before each jump."""
    C, Bp, L, m, bb, snaps = [Fraction(1)], [Fraction(1)], 0, 1, Fraction(1), []
    for n in range(len(s)):
        d = s[n] + sum(C[i] * s[n - i] for i in range(1, L + 1))
        if d == 0:
            m += 1
            continue
        T, coef = C[:], d / bb
        C = C + [Fraction(0)] * (len(Bp) + m - len(C))
        for i, x in enumerate(Bp):
            C[i + m] -= coef * x
        if 2 * L <= n:
            snaps.append((L, T, n))
            L, Bp, bb, m = n + 1 - L, T, d, 1
        else:
            m += 1
    return snaps


def primitive(C, L):
    C = (C + [Fraction(0)] * (L + 1))[:L + 1]
    den = 1
    for x in C:
        den = den * x.denominator // gcd(den, x.denominator)
    ints = [int(x * den) for x in C]
    g = 0
    for x in ints:
        g = gcd(g, x)
    return [x // g for x in ints]


def classical(M):
    def digsum(n, k):
        t = 0
        while n:
            t, n = t + n % k, n // k
        return t
    def rs(n):
        c = 0
        while n:
            c += (n & 3) == 3
            n >>= 1
        return c % 2
    def pf(n):
        n += 1
        while n % 2 == 0:
            n //= 2
        return 1 if n % 4 == 1 else 0
    def bsw(n):
        return 1 if n == 0 else int(all(len(x) % 2 == 0 for x in bin(n)[2:].split('1')))
    p3 = {3 ** i for i in range(40)}
    return {"Thue-Morse 0/1": [digsum(n, 2) % 2 for n in range(M)],
            "Rudin-Shapiro 0/1": [rs(n) for n in range(M)],
            "paperfolding 0/1": [pf(n) for n in range(M)],
            "Baum-Sweet": [bsw(n) for n in range(M)],
            "s_6(n) mod 2": [digsum(n, 6) % 2 for n in range(M)],
            "char {3^n}": [int(n in p3) for n in range(M)]}


def random_automatic(rng, M):
    while True:
        k, ns, no = rng.choice([2, 3]), rng.choice([2, 3, 4]), rng.choice([2, 3])
        delta = [[rng.randrange(ns) for _ in range(k)] for _ in range(ns)]
        out = [rng.randrange(no) for _ in range(ns)]
        a = []
        for n in range(M):
            s, ds = 0, []
            while n:
                ds.append(n % k)
                n //= k
            for d in reversed(ds):
                s = delta[s][d]
            a.append(out[s])
        if len(set(a[M // 2:])) > 1:
            return a, k


def ff_exponent(a, lo=40):
    return max([1 + d1 / d0 for d0, d1 in bm_mod(a) if d0 >= lo and d0 + d1 <= len(a)], default=0)


def real_exponent(a, b, lo=40):
    N = len(a)
    X = 0
    for x in a:
        X = X * b + x
    x, y, p0, q0, p1, q1, best, lnb = X, b ** N, 0, 1, 1, 0, 0, math.log(b)
    while y:
        t = x // y
        x, y = y, x - t * y
        p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
        lq = math.log(q1)
        if lq > 0.45 * N * lnb:
            break
        if lq >= lo * lnb and y:
            best = max(best, 1 + math.log((x // y) * q1 + q0) / lq)
    return best


def affine_repetition_exponent(a, lo=40):
    N, vals, best = len(a), sorted(set(a)), 0
    maps = []
    for img in itertools.product(vals, repeat=len(vals)):
        phi = dict(zip(vals, img))
        x0, x1 = vals[0], vals[1]
        al = Fraction(phi[x1] - phi[x0], x1 - x0)
        if all(al * x + phi[x0] - al * x0 == phi[x] for x in vals):
            maps.append(phi)
    ident = dict(zip(vals, vals))
    for v in range(1, N // 2):
        for phi in maps:
            run = [0] * (N - v + 1)
            for n in range(N - v - 1, -1, -1):
                run[n] = run[n + 1] + 1 if a[n + v] == phi[a[n]] else 0
            for i in range(N - v):
                if i + v >= lo and i + v + run[i] < N - 1:
                    best = max(best, (i + v + run[i]) / (i + v + (phi != ident)))
    return best


def _pdiv(f, g):
    f = f[:]
    while len(f) >= len(g) and any(f):
        c, d = f[-1] / g[-1], len(f) - len(g)
        for i in range(len(g)):
            f[i + d] -= c * g[i]
        while f and f[-1] == 0:
            f.pop()
    return f


def _pgcd(f, g):
    while g and any(g):
        f, g = g, _pdiv(f, g)
    return f


def gcd_excess(a, bases, vmin=12):
    """For each maximal repetition (m, v) with run >= v + 20 (not truncated), return
    (v, log_b of gcd(w(b), b^v - 1) / G(b), deg G), where w is the period word and
    G = gcd(w(z), z^v - 1) over Q."""
    N, res = len(a), {b: [] for b in bases}
    for v in range(vmin, N // 4):
        m = 0
        while m + v < N:
            if a[m] == a[m + v] and (m == 0 or a[m - 1] != a[m - 1 + v]):
                r = 0
                while m + v + r < N and a[m + r] == a[m + v + r]:
                    r += 1
                if r >= v + 20 and m + v + r < N:
                    w = [Fraction(a[m + v - 1 - i]) for i in range(v)]
                    while w and w[-1] == 0:
                        w.pop()
                    if w:
                        G = _pgcd([Fraction(-1)] + [Fraction(0)] * (v - 1) + [Fraction(1)], w)
                        for b in bases:
                            W = 0
                            for i in range(m, m + v):
                                W = W * b + a[i]
                            Gb = abs(sum(c * b ** i for i, c in enumerate(G)) / G[-1])
                            ex = math.log(Fraction(gcd(W, b ** v - 1)) / Gb) / math.log(b)
                            res[b].append((v, round(ex, 2), len(G) - 1))
                m += r + 1
            else:
                m += 1
    return res


def main():
    cmd = sys.argv[1]
    if cmd == "heights":
        M = int(sys.argv[2])
        for name, a in classical(M).items():
            pts = []
            for L, C, n in bm_exact([Fraction(x) for x in a]):
                if L in (32, 64, 96, 128, 160, 192):
                    H = max(abs(x) for x in primitive(C, L))
                    pts.append((L, round(math.log(H) / L, 3)))
            print(f"{name:20s} (degree, log H / degree):", pts, flush=True)
        return
    seed, M, T = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    for trial in range(T):
        a, k = random_automatic(rng, M)
        e = ff_exponent(a[:min(M, 1600)])
        if cmd == "survey":
            B = max(a)
            r = [(b, round(real_exponent(a, b), 2)) for b in range(B + 2, B + 6)]
            print(trial, "k", k, "ff", round(e, 2), "real", r, flush=True)
        elif e > 2.2 and cmd == "repetition":
            # both exponents over degrees >= 20; a repetition of degree D
            # can correspond to a Pade approximant of smaller degree, so ff >= repetition here.
            print(trial, "k", k, "ff", round(ff_exponent(a, 20), 3),
                  "affine repetition", round(affine_repetition_exponent(a, 20), 3), flush=True)
        elif cmd == "excess":
            B = max(a)
            for b, L in gcd_excess(a, [B + 2, B + 3, B + 4]).items():
                if L:
                    big = [x[1] / x[0] for x in L if x[0] >= 100]
                    print(trial, "k", k, "b", b, "repetitions", len(L),
                          "max log_b excess", max(x[1] for x in L),
                          "max excess/v (v>=100)", round(max(big), 3) if big else None, flush=True)
        elif e > 2.2 and cmd == "complexity":
            pn = [round(len({tuple(a[i:i + n]) for i in range(len(a) - n)}) / n, 2) for n in (50, 100, 200)]
            print(trial, "k", k, "ff", round(e, 2), "p(n)/n at 50,100,200:", pn, flush=True)


if __name__ == "__main__":
    main()
