"""Integer-polynomial certificate for the cubic rising-binomial conjecture.

Run with Python 3.9+ using 'python verify.py'. No dependencies, files, network,
prior data or floating point. Optional --csv writes the three coefficient tables.
A triple (i,j,k) stands for X^i Y^j Z^k. All polynomial operations are exact.
"""
from itertools import product
from pathlib import Path
import csv
import sys


class Poly(dict):
    """Sparse three-variable polynomial over Z. Zero coefficients are omitted."""

    def __init__(self, x=0):
        if isinstance(x, int):
            x = {(0, 0, 0): x}
        super().__init__((e, a) for e, a in x.items() if a)

    def __add__(self, other):
        out = self.copy()
        for e, a in Poly(other).items():
            out[e] = out.get(e, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -a for e, a in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        for ((i, j, k), a), ((u, v, w), b) in product(self.items(), Poly(other).items()):
            e = (i + u, j + v, k + w)
            out[e] = out.get(e, 0) + a*b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, m):
        if m < 0:
            raise ValueError("negative power")
        out = Poly(1)
        for _ in range(m):
            out = out*self
        return out

    def divmon(self, a, u, v, w):
        """Exact division by a X^u Y^v Z^w, failing on any nonzero remainder."""
        out = {}
        for (i, j, k), b in self.items():
            e = (i-u, j-v, k-w)
            if min(e) < 0 or b % a:
                raise ArithmeticError(f"not divisible at {(i,j,k)}")
            out[e] = b//a
        return Poly(out)

    def sub2(self, x, y, z, degree):
        """Return 2^degree times self(x/2,y/2,z/2)."""
        xs, ys, zs = [[Poly(a)**i for i in range(degree+1)] for a in (x, y, z)]
        out = Poly()
        for (i, j, k), b in self.items():
            if i+j+k > degree:
                raise ArithmeticError("degree bound violated")
            out += (b << (degree-i-j-k)) * xs[i] * ys[j] * zs[k]
        return out


X, Y, Z = [Poly({e: 1}) for e in [(1,0,0), (0,1,0), (0,0,1)]]


def data(h, n):
    a = h+n
    u, v = (n+1)*a, n*(a+1)
    T = u**2 + u*v + v**2
    J = -3*h**3 + 7*h**2*n + 3*h*n**2 - 5*n**3
    P = 24*h**4*n**2*a**2

    def F(y):
        return T*y*(24*h**2*n**2*a**2 + 2*h*a**4 + n*J*(y**2-1))
    return a, T, P, F


def interior(h, n, d):
    a, T, P, F = data(h, n)
    b, c = (a+d)*(h-d), (a-d)*(h+d)
    g = n**3*(((a+d)*(a+d+1))**3 + ((a-d)*(a-d+1))**3)
    g -= 2*(n+1)**3*((a+d)*(a-d))**3
    E = P*g + b**3*F(2*d+1) - c**3*F(2*d-1)
    square = 4*h**2*a**7*T*(h-3*d**2)**2
    return E, square


def edge(h, n):
    _, _, P, F = data(h, n)
    r, x, t = n-h, 2*h-n, 2*h-1
    val = P*(n**3*(2*n*(2*n+1))**3 - 2*(n+1)**3*(4*n*h)**3)
    val -= (2*n*h)**3 * F(2*r-1)
    return t**3*val + P*n**6*(4*(2*n+1)*x)**3


def certificates():
    # Here X=h, Y=n, Z=d. In particular neither d nor a parameter is sampled.
    E, square = interior(X, Y, Z)
    Q = (E-square).divmon(4, 0, 0, 2)
    if E != square + 4*Z**2*Q or any(k % 2 for i, j, k in E):
        raise ArithmeticError("square decomposition or parity")
    G = edge(X, Y)
    B = G.divmon(8, 3, 2, 0)
    if G != 8*X**3*Y**2*B:
        raise ArithmeticError("edge factorization")
    # The substitutions below use the new, nonnegative indeterminates X,Y,Z.
    # The calls clear all powers of 2 before collecting coefficients.
    return {
        "near": Q.sub2(2*X+1, 2*X+2*Y+2, 1, 15),
        "far": Q.sub2(2*X+2*Z+2, 2*X+2*Y+4*Z+4, 2*Z+2, 15),
        "edge": B.sub2(2*X+2*Y+1, 2*X+4*Y+2, 0, 15),
    }


def check():
    for name, f in certificates().items():
        if not f or min(f.values()) <= 0:
            raise ArithmeticError(f"{name}: nonpositive coefficient")
        constant = f.get((0,0,0), 0)
        if name == "edge":
            if f.get((3,0,0),0) <= 0 or f.get((0,3,0),0) <= 0:
                raise ArithmeticError("edge lacks strict positivity witnesses")
        elif constant <= 0:
            raise ArithmeticError("interior lacks positive constant")
        print(name, "count", len(f), "min", min(f.values()), "const", constant,
              "X^3", f.get((3,0,0),0), "Y^3", f.get((0,3,0),0),
              "max_degree", max(sum(e) for e in f), "sum", sum(f.values()))
        if "--csv" in sys.argv:
            with Path(__file__).with_name(name+".csv").open("w", newline="") as stream:
                table = csv.writer(stream)
                table.writerow(["X", "Y", "Z", "coefficient"])
                table.writerows([*e, f[e]] for e in sorted(f))
    print("PASS: two polynomial identities and three positive-coefficient certificates.")


if __name__ == "__main__":
    check()
