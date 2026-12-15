"""Verify the three factorizations in Appendix C using only integer arithmetic.

The variable x equals n+1.  Each identity has degree at most 10, so agreement
at eleven distinct integers proves equality in Z[x].  The recurrence in m
is algebraic. The Lean proof additionally checks the original polynomial
coefficient and the induction at every exponent and index.
"""
from math import comb


def factors(x):
    return (3*x**4 - 4*x**3 - 24*x**2 - 40*x - 16,
            11*x**7 - 23*x**6 - 147*x**5 - 333*x**4 - 404*x**3 - 280*x**2 - 104*x - 16,
            x**5 - 22*x**4 - 30*x**3 - 15*x**2 - 8*x - 4)


def sequence(x, m):
    a, b, c = x*(x-1), (x+1)*(x+2), x*(x+1)
    d, s = 2*(x*x-1), 2*x*x
    return ((s-b)*b**m - (s-c)*c**m,
            (s-a)*a**m + (s-b)*b**m - 2*(s-c)*c**m,
            a**m + b**m - 2*c**m + d**m - s**m)


def q_two(n, m):
    if n < 3:
        raise ValueError("Three complete coefficients are needed")
    def prod(u, v):
        return sum((comb(u+k, k)*comb(v+2-k, 2-k))**m for k in range(3))
    return prod(n-1, n+1) - prod(n, n)


def check():
    for x in range(11):
        p, f, u = factors(x)
        if sequence(x, 4) != (2*(x+1)**5*p, 2*(x+1)*f, -8*(x+1)*u):
            raise ArithmeticError(("Fourth-power factorization", x))
    if factors(24) != (925232, 44769081392, 239996):
        raise ArithmeticError("Initial values")
    print("PASS: all three degree <= 10 polynomial identities by exact interpolation.")
    for n, m, expected in [(7, 5, -499140), (22, 4, 1119504), (23, 4, -2999950)]:
        if q_two(n, m) != expected:
            raise ArithmeticError((n, m))
    for n in range(23, 61):
        x = n+1
        a, b, c = x*(x-1), (x+1)*(x+2), x*(x+1)
        d, s = 2*(x*x-1), 2*x*x
        for m in range(4, 21):
            T, F, U = sequence(x, m)
            expected = (c*T+(b-c)*(s-b)*b**m, a*F+2*(c-a)*T+2*(s-b)*b**m,
                        s*U-F-(s-d)*d**m)
            if sequence(x, m+1) != expected or U != 2**m*q_two(n, m):
                raise ArithmeticError(("Recurrence or normalization", n, m))
            if not (T >= 0 and F >= 0 and U < 0):
                raise ArithmeticError(("Sign", n, m))
    print("PASS: numerical examples and recurrence tests, 23 <= n <= 60, 4 <= m <= 20.")


if __name__ == "__main__":
    check()
