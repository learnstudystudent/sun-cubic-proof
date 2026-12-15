"""Optional check of Appendix A. Requires SymPy. Not a premise of the theorem."""
import sympy as s
h,n,d,sigma,z,rho,t = s.symbols("h n d sigma z rho t")
j0,j1,j2,j3 = s.symbols("j0:4")
J = j0*h**3+j1*h*h*n+j2*h*n*n+j3*n**3
beta = j0+j1+j2+j3
a = h+n
u,v = (n+1)*a,n*(a+1)
T,P = u*u+u*v+v*v,24*h**4*n**2*a**2
def F(y):
    return T*y*(24*h*h*n*n*a*a+2*sigma*h*a**4+n*J*(y*y-1))
def f(x): return (x*(x+1))**3
g = n**3*(f(a+d)+f(a-d))-2*(n+1)**3*(a*a-d*d)**3
E = P*g+((a+d)*(h-d))**3*F(2*d+1)-((a-d)*(h+d))**3*F(2*d-1)
S = 4*h*h*a**7*T*(h-3*d*d)**2
G = (2*h-1)**3*(P*(n**3*f(2*n)-2*(n+1)**3*(4*n*h)**3)
    -(2*n*h)**3*F(2*(n-h)-1))+P*n**6*(4*(2*n+1)*(2*h-n))**3
def leading(p,deg,co):
    pt=s.Poly(p.subs({d:rho*t,n:t*t+z*t,h:t*t}),t)
    if pt.degree()!=deg or s.expand(pt.LC()-co): raise ArithmeticError("leading term")
w=rho*rho
leading(E,30,768*(8*sigma+(3*beta-30-24*sigma)*w+(78-3*beta)*w**2))
leading(G,37,6144*z*(24-8*sigma+(2-beta)*z*z))
weighted=s.Poly(E.subs(sigma,1),h,n,d)
hi=sum(c*h**i*n**j*d**k for (i,j,k),c in weighted.terms() if 2*i+2*j+k==30)
if max(2*i+2*j+k for i,j,k in weighted.monoms())!=30: raise ArithmeticError("degree")
if s.expand(s.expand(hi).coeff(d,4)-144*h*h*n**4*a**4*(-J+16*h*h*n+12*h*n*n-2*n**3)):
    raise ArithmeticError("d^4")
selected=hi.subs({j0:-3,j1:7,j2:3,j3:-5})
part=12*h*h*n*n*a**7*((a*h)**2-24*h*h*n*d*d+36*n*n*d**4)
split=12*h*h*n*n*a**7*(a*a*(h-3*d*d)**2+6*h*(n-h)**2*d*d+9*(n-h)*(3*n+h)*d**4)
if s.expand(selected-part) or s.expand(part-split): raise ArithmeticError("squares")
print("PASS: Appendix A leading coefficients and the weighted-square identity.")
