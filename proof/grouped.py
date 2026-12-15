"""An alternative short sign test for Q, using its five homogeneous parts.
No Lean or SymPy needed. The two original internal tables are not read.
"""
from verify import Poly, X, Y, Z, interior
from pathlib import Path
from collections import Counter
import csv
import sys


def evidence():
    E, S = interior(X, Y, Z)
    Q = (E-S).divmon(4,0,0,2)
    # Here X=l, Y=n-k, Z=d=(k-l)/2.  Z >= 1/2 if k>l.
    U = Q.sub2(2*(X+Z),2*(X+Y+2*Z),2*Z,15).divmon(2**15,0,0,0)
    counts = Counter(sum(e) for e in U)
    if set(counts) != set(range(11,16)):
        raise ArithmeticError("Unexpected degrees")
    neg = sorted((e,-a) for e,a in U.items() if a<0)
    left = U.copy()
    linears, quadratics = [], []
    # pop each coefficient used, so that no coefficient can be used twice.
    for (i,j,k),b in neg:
        if left.pop((i,j,k)) != -b:
            raise ArithmeticError("Negative monomial mismatch")
        c = left.pop((i,j,k+1))
        if i+j+k == 11:
            if c < 2*b:
                raise ArithmeticError("linear")
            linears.append((i,j,k,b,c,c-2*b))
        elif i+j+k == 14:
            a = left.pop((i,j,k-1))
            if k<1 or a<=0 or c<=0 or 4*a*c-b*b<=0:
                raise ArithmeticError("quadratic")
            quadratics.append((i,j,k,a,b,c,4*a*c-b*b))
        else:
            raise ArithmeticError("Unexpected degree")
    if min(left.values())<=0 or left[(0,0,11)]!=49039:
        raise ArithmeticError("remaining monomials")
    print("Degree counts", sorted(counts.items()))
    print(len(linears), "linear blocks, minimum c-2b", min(r[-1] for r in linears))
    print(len(quadratics), "quadratic blocks, minimum 4ac-b^2", min(r[-1] for r in quadratics))
    print(len(left), "remaining monomials all positive, including 49039 Z^11.")
    print("PASS: Q(X+Z, X+Y+2Z, Z)>0 for all X,Y>=0 and Z>=1/2.")
    if "--csv" in sys.argv:
        for name, header, data in (
            ("linear",("i","j","k","b","c","c-2b"),linears),
            ("quadratic",("i","j","k","a","b","c","4ac-b^2"),quadratics),
            ("rest",("i","j","k","coefficient"),[(*e,left[e]) for e in sorted(left)]),
        ):
            with Path(__file__).with_name(name+".csv").open("w",newline="") as f:
                out=csv.writer(f)
                out.writerow(header)
                out.writerows(data)
    return linears,quadratics

if __name__ == "__main__":
    evidence()

