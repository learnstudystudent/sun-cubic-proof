"""A second check of the three positivity certificates, independent of verify.py.
Requires SymPy. Only polynomial identities and rational arithmetic are used.
Run 'python sympy_check.py'. Optional --csv compares against the supplied tables.
"""
from pathlib import Path
import csv
import sys
import sympy as s

h,n,d,X,Y,Z = s.symbols('h n d X Y Z')
a = n+h
T = ((n+1)*a)**2 + (n+1)*a*n*(a+1) + (n*(a+1))**2
J = -3*h**3 + 7*h*h*n + 3*h*n**2 - 5*n**3
P = 24*h**4*n**2*a**2

def F(y):
    return T*y*(24*h**2*n**2*a**2 + 2*h*a**4 + n*J*(y*y-1))

def f(t):
    return (t*(t+1))**3

g = n**3*(f(a+d)+f(a-d))-2*(n+1)**3*(a**2-d**2)**3
E = P*g+((a+d)*(h-d))**3*F(2*d+1)-((a-d)*(h+d))**3*F(2*d-1)
S = 4*h**2*a**7*T*(h-3*d**2)**2
G = ((2*h-1)**3*(P*(n**3*f(2*n)-2*(n+1)**3*(4*n*h)**3)
     -(2*n*h)**3*F(2*(n-h)-1))+P*n**6*(4*(2*n+1)*(2*h-n))**3)

Q = s.Poly(s.cancel((E-S)/(4*d*d)),h,n,d,domain=s.ZZ)
B = s.Poly(s.cancel(G/(8*h**3*n*n)),h,n,domain=s.ZZ)
if any(k%2 for (i,j,k),c in Q.terms()):
    raise ValueError("symmetry")
if s.expand(E-S-4*d*d*Q.as_expr()) or s.expand(G-8*h**3*n*n*B.as_expr()):
    raise ValueError("factorization")

def verify(name, p, args):
    q = s.Poly(2**15*p.as_expr().subs(dict(zip(p.gens,args))), X,Y,Z,domain=s.ZZ)
    if min(q.coeffs())<=0:
        raise ValueError(name)
    witnesses = [X**3,Y**3] if name=="edge" else [s.S.One]
    if any(q.coeff_monomial(m)<=0 for m in witnesses):
        raise ValueError("strictness "+name)
    print(name, len(q.terms()), min(q.coeffs()), q.TC(), sum(q.coeffs()))
    if "--csv" in sys.argv:
        with Path(__file__).with_name(name+".csv").open(encoding="utf-8") as stream:
            records = [tuple(map(int,row)) for row in list(csv.reader(stream))[1:]]
        if sorted(records)!=sorted([(*e,int(c)) for e,c in q.terms()]):
            raise ValueError("table mismatch "+name)

half=s.Rational(1,2)
verify("near",Q,(X+half, X+Y+1, half))
verify("far",Q,(X+Z+1, X+Y+2*Z+2, Z+1))
verify("edge",B,(X+Y+half,X+2*Y+1))
print("All polynomial coefficients and strictness witnesses verified with SymPy",s.__version__)

