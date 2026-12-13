"""Reduced period denominators of the words of `seqW w` (lean/AurifeuilleanFamily.lean).

For w = 2..5 and bases near 2w^2, print log_b(reduced denominator of W/(b^v - 1)) / v,
where W is the period word read in base b and v = 8s + 4 its length. The value is about 1/2
in general and about 1/4 in base 2w^2 (Aurifeuillean factorization of b^2 T^4 + 1).

Also reproduce the two normalized denominators of S_L in Section 2 of the paper.

Usage: python3 experiments/aurifeuillean_family.py
"""
from math import gcd, log


def word(w, s):
    """(2w) w^{2s+1} (2w)^s (2w-1)^{s+1} (3w-1)^{2s+1} (2w-1)^s (2w)^s."""
    return ([2 * w] + [w] * (2 * s + 1) + [2 * w] * s + [2 * w - 1] * (s + 1)
            + [3 * w - 1] * (2 * s + 1) + [2 * w - 1] * s + [2 * w] * s)


def reduced_ratio(w, b, s):
    digits = word(w, s)
    v = len(digits)
    value = 0
    for d in digits:
        value = value * b + d
    den = (b ** v - 1) // gcd(value, b ** v - 1)
    return log(den) / log(b) / v


def repetition_ratios(b):
    """Read the prefix and period directly from the digits for w = 2."""
    prefix = 0
    for m in (32, 1024):
        digits = word(2, m // 8)
        period = 0
        for digit in digits:
            period = period * b + digit
        divisor = b ** len(digits) - 1
        numerator = prefix * divisor + period
        denominator = b ** m * divisor
        q = denominator // gcd(numerator, denominator)
        yield log(q, b) / m
        if m == 32:
            for digit in digits * 8:
                prefix = prefix * b + digit
            prefix *= b ** (1024 - m - 8 * len(digits))


def main():
    for b in (8, 9):
        print(f"b = {b}, log_b(q_L)/m:", [round(x, 6) for x in repetition_ratios(b)])
    for w in (2, 3, 4, 5):
        special = 2 * w * w
        print(f"w = {w}, exceptional base {special}")
        for b in sorted({special - 1, special, special + 1, 3 * w + 1, 3 * w + 2}):
            row = [round(reduced_ratio(w, b, s), 3) for s in (2, 4, 6)]
            print(f"  b = {b:3d}  s = 2, 4, 6: {row}")


if __name__ == "__main__":
    main()
