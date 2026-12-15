"""Exact integer check for the three sign tests, with no external data.
Run with Python 3.10+ using python digits.py. No third-party dependencies.
The printed witness script of the paper uses the same code.
"""
if not __debug__:
    raise RuntimeError("Run without -O so that assertions are enabled")

def pack(H, N, D):
    A = N+H
    u, v = (N+2)*A, N*(A+2)
    T, P = u*u+u*v+v*v, 24*H**4*N**2*A**2
    J = -3*H**3+7*H*H*N+3*H*N*N-5*N**3
    def F(y):
        return T*y*(24*H*H*N*N*A*A+4*H*A**4+N*J*(y*y-4))
    def f(t):
        return (t*(t+2))**3
    if D:
        g = N**3*(f(A+D)+f(A-D))-2*(N+2)**3*(A*A-D*D)**3
        E = (P*g+((A+D)*(H-D))**3*F(2*D+2)
             -((A-D)*(H+D))**3*F(2*D-2))
        S = 4*H*H*A**7*T*(2*H-3*D*D)**2
        return divmod(E-S, 4*D**2)
    G = ((2*H-2)**3*(P*(N**3*f(2*N)-2*(N+2)**3*(4*N*H)**3)
         -(2*N*H)**3*F(2*(N-H)-2))+P*N**6*(4*(2*N+2)*(2*H-N))**3)
    return divmod(G, 8*H**3*N**2)

def unpack(pair):
    v, r = pair
    assert r == 0
    table = {}
    for i in range(4096):
        v, b = divmod(v, B)
        if b >= B//2:
            v, b = v+1, b-B
        if b:
            assert b > 0
            table[i] = b
    assert v == 0
    return table

B = 2**96
X, Y, Z = B, B**16, B**256
p = unpack(pack(2*X+1, 2*X+2*Y+2, 1))
q = unpack(pack(2*X+2*Z+2, 2*X+2*Y+4*Z+4, 2*Z+2))
r = unpack(pack(2*X+2*Y+1, 2*X+4*Y+2, 0))
assert p[0] > 0 and q[0] > 0
assert (r[3], r[48]) == (268959744, 77856768)
def degree(i):
    return i % 16 + i//16 % 16 + i//256
if __name__ == "__main__":
    for row in (p, q, r):
        print(max(map(degree, row)), len(row), min(row.values()), row.get(0, 0))
