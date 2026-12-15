"""Disassemble the big three-variable positivity proof into homogeneous parts.
The powers of 2 below only cancel the scaling used by Poly.sub2.
"""
from pathlib import Path
from verify import X, Y, Z, Poly, interior

def subst(p, x, y, z):
    return p.sub2(2*x,2*y,2*z,15).divmon(32768,0,0,0)

def terms():
    E, S = interior(X,Y,Z)
    q = (E-S).divmon(4,0,0,2)
    M = [Poly({(a,b,0):v for (a,b,c),v in q.items() if a+b+c==i})
         for i in range(11,16)]
    H = [subst(m,1+X,2+X+Y,0) for m in M]
    V = Poly({(i,j,k):-v for (i,j,k),v in H[3].items() if v<0 and i==0 and 7<=j<=10})
    U = Poly({e:-v for e,v in H[3].items() if v<0 and e not in V})
    L = 2*H[0]+H[1]
    A = 58*H[2]-29*U-24*V
    B = H[3]+U+V
    C = 48*H[4]-24*U-29*V
    tables = dict(L=L,M=H[1],A=A,B=B,C=C,U=U,V=V)
    for name,p in tables.items():
        if min(p.values())<=0:
            raise ArithmeticError(name)
    if L.get((0,0,0),0)<=0:
        raise ArithmeticError("strictness")
    if len(M)!=5 or sum(len(m) for m in M)!=len(q):
        raise ArithmeticError("homogeneous split")
    return q,M,H,tables

def check_compact():
    q,_,H,t = terms()
    lhs = subst(q, Z*(X+1), Z*(X+Y+2), Z)
    rhs = Z**11 * (696*t['L']+696*(2*Z-1)*t['M'] + Z**2*(
        24*t['A'] + 1392*Z*t['B'] + 29*Z**2*t['C'] +
        696*t['U']*(Z-1)**2 + t['V']*(29*Z-24)**2))
    if 1392*lhs != rhs:
        raise ArithmeticError("weighted identity")
    print("Table   count    min       constant        sum")
    for name,p in t.items():
        print(name, len(p), min(p.values()), p.get((0,0,0),0), sum(p.values()))
    print("PASS: seven bivariate polynomials and the sum-of-squares identity.")

if __name__ == "__main__":
    check_compact()

