import sympy as s
h,n,d,X,Y,Z = s.symbols("h n d X Y Z")
a = h+n
u,v = (n+1)*a,n*(a+1)
T,P = u*u+u*v+v*v,24*h**4*n**2*a**2
J = -3*h**3+7*h*h*n+3*h*n*n-5*n**3
def F(y):
    return T*y*(24*h*h*n*n*a*a+2*h*a**4+n*J*(y*y-1))
def f(x):
    return (x*(x+1))**3
g = n**3*(f(a+d)+f(a-d))-2*(n+1)**3*(a*a-d*d)**3
E = P*g+((a+d)*(h-d))**3*F(2*d+1)-((a-d)*(h+d))**3*F(2*d-1)
S = 4*h*h*a**7*T*(h-3*d*d)**2
G = (2*h-1)**3*(P*(n**3*f(2*n)-2*(n+1)**3*(4*n*h)**3)
    -(2*n*h)**3*F(2*(n-h)-1))+P*n**6*(4*(2*n+1)*(2*h-n))**3
def exact(p,b):
    q = s.Poly(s.cancel(p/b),h,n,d,domain=s.ZZ).as_expr()
    assert s.expand(p-b*q) == 0
    return q
Q,B = exact(E-S,4*d*d),exact(G,8*h**3*n*n)
r = s.Rational(1,2)
def check(p,vals,needed):
    expr = p.subs(dict(zip([h,n,d],vals)))
    t = s.Poly(2**15*expr,X,Y,Z,domain=s.ZZ)
    assert min(t.coeffs()) > 0
    assert all(t.coeff_monomial(m)>0 for m in needed)
    print(len(t.terms()),min(t.coeffs()),t.TC())
check(Q,[X+r,X+Y+1,r],[1])
check(Q,[X+Z+1,X+Y+2*Z+2,Z+1],[1])
check(B,[X+Y+r,X+2*Y+1,0],[X**3,Y**3])
