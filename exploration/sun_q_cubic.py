"""Exact coefficient checks for the rising-binomial part of Sun's Conjecture 1.1(i).

Run: python sun_q_cubic.py 200
Reference: https://arxiv.org/html/2505.02767v4
All calculations use arbitrary-precision integers. A finite test cannot
establish the conjecture for arbitrary n.
"""

from math import comb
from argparse import ArgumentParser


def row(n, m=3):
    return [comb(n + k, k) ** m for k in range(n + 1)]


def coeff(a, b, j):
    lo = max(0, j + 1 - len(b))
    hi = min(len(a), j + 1)
    return sum(a[k] * b[j - k] for k in range(lo, hi))


def delta(n, m, j):
    a, b, c = (row(i, m) for i in (n - 1, n, n + 1))
    return coeff(a, c, j) - coeff(b, b, j)


def scan(limit):
    a, b = row(0), row(1)
    positives = zeros = 0
    for n in range(1, limit + 1):
        c = row(n + 1)
        for j in range(2 * n + 1):
            d = coeff(a, c, j) - coeff(b, b, j)
            if j == 0:
                if d != 0:
                    raise ArithmeticError((n, j, d))
                continue
            if d < 0:
                print(f"Counterexample: m=3 n={n} j={j} coefficient={d}")
                return False
            positives += d > 0
            zeros += d == 0
        a, b = b, c
    print(f"m=3 n=1..{limit}: constants=0 in all rows")
    print(f"Nonconstant coefficients: positive={positives} zero={zeros} negative=0")
    return True


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=200)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    for m, n in [(4, 23), (5, 7)]:
        print(f"Control: m={m} n={n} j=2 coefficient={delta(n, m, 2)}")
    raise SystemExit(0 if scan(args.limit) else 1)
