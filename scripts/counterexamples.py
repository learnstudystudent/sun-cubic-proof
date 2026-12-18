"""Two published counterexamples to the all-exponents assertion.

Only the Python standard library is used. See COUNTEREXAMPLES.md for
attribution and the precise quantifiers. This is a finite calculation.
"""
from math import comb


def row(n, m):
    return [comb(n + k, k) ** m for k in range(n + 1)]


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def verify(m, n, expected):
    if m < 2 or n < 3:
        raise ValueError("the short formula here assumes m >= 2 and n >= 3")
    a, b, c = (row(i, m) for i in (n - 1, n, n + 1))
    left, right = product(a, c), product(b, b)
    if len(left) != 2 * n + 1 or len(right) != len(left):
        raise ArithmeticError("truncation")
    coeff = left[2] - right[2]
    short = (comb(n + 1, 2) ** m + (n * (n + 2)) ** m + comb(n + 3, 2) ** m
             - 2 * comb(n + 2, 2) ** m - (n + 1) ** (2 * m))
    if coeff != expected or coeff != short or coeff >= 0:
        raise ArithmeticError((m, n, coeff, short, expected))
    print(f"m={m}, n={n}, [q^2] = {left[2]} - {right[2]} = {coeff}")


if __name__ == "__main__":
    verify(5, 7, -499140)     # Qiping Zhou, MathOverflow answer 513542
    verify(4, 23, -2999950)  # Shivam Patel, MathDB lbc3ab2b3f1d
    print("PASS: both full convolutions agree with the degree-two formula.")
