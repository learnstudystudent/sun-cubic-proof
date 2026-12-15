"""Numerical audit of the exact telescoping identity, independent of verify.py.
The example and finite tests are illustrations; the .lean files prove the result.
"""
from fractions import Fraction as Q
from math import comb
from sys import argv


def binom(n,k):
    return comb(n+k,k)


def polynomial(n,j):
    def convolution(u,v):
        return sum((binom(u,k)*binom(v,j-k))**3
                   for k in range(max(j-v,0), min(u,j)+1))
    return convolution(n-1,n+1)-convolution(n,n)


def audit(n,j,verbose=False):
    h=Q(j,2)
    a=n+h
    T=(a*(n+1))**2+a*(n+1)*n*(a+1)+(n*(a+1))**2
    P=24*h**4*n**2*a**2
    N=n**6*(n+1)**3*P
    J=-3*h**3+7*h*h*n+3*h*n*n-5*n**3
    def F(y):
        return T*y*(24*h**2*n**2*a**2 + 2*h*a**4 + n*J*(y**2-1))
    def A(k):
        return (binom(n-1,k)*binom(n+1,j-k))**3
    def C(k):
        return (binom(n,k)*binom(n,j-k))**3
    def W(k):
        return (binom(n-1,k)*binom(n-1,j-k))**3
    def H(k):
        if k>j: return 0
        return W(k)*((n+j-k)*k)**3*F(2*k-j-1)
    lo,hi=(0,j+1) if j<n else (j-n+1,n)
    s=Q(0)
    if verbose:
        print("n",n,"j",j)
        print("P",P,"N",N)
    for k in range(lo,hi):
        l=j-k
        d=Q(k-l,2)
        b=(n+k)*l
        c=(n+l)*k
        g=n**3*(((n+k)*(n+k+1))**3+((n+l)*(n+l+1))**3)
        g-=2*(n+1)**3*((n+l)*(n+k))**3
        E=P*g+b**3*F(2*d+1)-c**3*F(2*d-1)
        if W(k)*E != N*(A(k)+A(l)-2*C(k))+H(k+1)-H(k) or E<=0:
            raise ArithmeticError((n,j,k))
        if verbose and k<=l:
            print("pair",k,l,"before",A(k)+A(l)-2*C(k),"change",(H(k+1)-H(k))/N,"after",W(k)*E/N)
        s+=W(k)*E/(2*N)
    if j>=n:
        x=j-n
        B=A(x)+(A(x-1) if x>0 else 0)-2*C(n)
        G=(j-1)**3*(P*(n**3*(2*n*(2*n+1))**3-2*(n+1)**3*(4*n*h)**3)
                      -(2*n*h)**3*F(2*(n-h)-1))+P*n**6*(4*(2*n+1)*x)**3
        if (j-1)**3*(N*B-H(n)) != W(n)*G or H(x+1)!=-H(n) or G<=0:
            raise ArithmeticError((n,j,'edge'))
        if verbose: print("edge",x,n,"before",B,"change",-H(n)/N,"after",B-H(n)/N)
        s+=B-H(n)/N
    if s!=polynomial(n,j) or s<=0: raise ArithmeticError((n,j,s))
    if verbose: print("total",s)


if __name__=='__main__':
    audit(6,7,True)
    limit=int(argv[1]) if len(argv)>1 else 25
    for n in range(1,limit+1):
        if polynomial(n,0)!=0 or polynomial(n,2*n)<=0 or polynomial(n,2*n+1)!=0:
            raise ArithmeticError(n)
        if n>=2:
            for j in range(1,2*n): audit(n,j)
    print("Direct identities checked through n =",limit)
