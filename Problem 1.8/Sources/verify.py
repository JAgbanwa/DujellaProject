"""Finite algebra checks for selected identities in the research draft.
The asymptotic estimates and termination argument need mathematical review.
"""
from sympy import symbols, expand, cancel, binomial, Rational as R, I, sqrt

def zero(X): assert cancel(X)==0, X

a,b,c,d,n,x,y,h,s,t,r,e,P,U,J,L,z=symbols('a b c d n x y h s t r e P U J L z')
f=x*x+x*y+y*y
w=I*sqrt(2)
X=(5-2*w)*x-4*w*y
Y=4*w*x+(5+2*w)*y
zero(X**2+X*Y+Y**2-f)
zero((x*y+n/2)**2-(x**2-n)*(y**2-n)-a*a*n-n*(f-a*a-3*n/4))
zero((x+y)**2-n-(x*x-n)-(y*y-n)-2*(x*y+n/2))

k=symbols('k')
for v,R0 in zip([1,k*k-1,k*(k+2)], [2*k**2+2*k-1,2*k**3+2*k**2-2*k-1,2*k**3+4*k**2-1]):
    zero(v*4*k*(k+1)*(k*k+k-1)+1-R0**2)
# The fixed-triple map and both uses of the E identity.
delta_ab=2*x*U*t-U**2*t**2
delta_ac=2*x*t-t**2
zero((delta_ab-U*delta_ac)/(U*(1-U))-t*t)
zero((t*t+delta_ac)**2/(4*t*t)-x*x)
zero((n*(a+b+c)+2*a*b*c)**2-4*(a*b+n)*(a*c+n)*(b*c+n)-n*n*((c-a-b)**2-4*(a*b+n)))

# The binomial-series recurrence and overlapped coefficient contradiction.
f=[1,-h]
for j in range(2,12):
    f.append(expand(((2*j-3)*h*f[-1]-(j-3)*f[-2])/j))
for j in range(12):
    zero(sum(f[m]*f[j-m] for m in range(j+1))-([1,-2*h,1]+[0]*9)[j])
j=symbols('j')
zero((j-1)*f[2]-(2*j-5)*h*f[3]+(j-4)*f[4]-3*j*(1-h*h)**2/8)
zero((x**4+x*x/2+1)**2-(x*x+1)*(x**6+1)-R(9,4)*x**4)

# Formal coefficientwise relation and Catalan identities on pp. 14-15.
u,v,l=symbols("u v l")
E=h-v*l
for m in range(2,8):
    def ej(j): return R((-1)**j,2**j)*binomial(2*j,j)
    def Lj(j):
        return -a**j*u+(l-v)*sum(ej(i)*a**(j-i)*E**i for i in range(j+1))
    G=(l*l-v*v)*Lj(m-1)+ej(m)*(l+v)*E**m
    zero((a*G-(l*l-v*v)*Lj(m)+2*ej(m)*(l+v)*E**(m+1)).subs(h,((l*l-v*v-a)/2+v*v)))
    zero(2*binomial(2*m,m)-binomial(2*m+1,m)-binomial(2*m,m)/(m+1))
    zero(2*binomial(2*m-2,m-1)-binomial(2*m,m)/2-binomial(2*m-2,m-1)/m)

# Matrix congruences (6), without assuming independent square roots.
# In each parity reduce s^2=pc+n by replacing paired powers.
p,eps=symbols('p eps')
def diag(k):
    return sum(binomial(k,i)*(p*c)**(i//2)*(p*c+n)**((k-i)//2)*s**((k-i)%2)
               for i in range(0,k+1,2))
def lower(k):
    return c*sum(binomial(k,i)*(p*c)**((i-1)//2)*(p*c+n)**((k-i)//2)*s**((k-i)%2)
               for i in range(1,k+1,2))
for k in range(1,21):
    even=(diag(2*k)*z+lower(2*k)*u)/n**k
    odd=(diag(2*k+1)+eps*lower(2*k+1))/n**k
    for A in [even-z-2*c*(k*k*p*z+k*s*u)/n,odd-s-2*c*k*(k+1)*p*s/n-eps*(2*k+1)*c]:
        zero(A.subs(c,0))
        zero(A.diff(c).subs(c,0))

# Equation (11) and specialization at c=0.
zero((r*s-h)**2-(r*r-n)*(s*s-n)-a*a*n-(n*(r*r+s*s)-2*h*r*s+h*h-n*n-a*a*n))
for sig in (1,-1):
    rr=(a*sig*sqrt(n)+h)/sqrt(n)
    zero(n*(rr**2+n)-2*h*rr*sqrt(n)+h*h-n*n-a*a*n)
for jj in range(1,50):
    for ii in [2*jj,-2*jj-1]:
        for tau in [1,-1]:
            for J0 in [0,-tau]:
                assert abs(J0*(1+2*ii)+ii*tau-2*jj*(jj+1)*tau) in (2*jj**2, 2*jj**2+4*jj+1)
# Tables on page 23, computed from the sum and product of roots.
for sig in (1,-1):
    m=2*L-(1-sig)//2
    rootsum=-m/L**2
    rootprod=(m*m-sig*L*(2*sig*L+1))/L**2
    zero(1+rootsum+rootprod-(3-3/L if sig==1 else 3-5/L+2/L**2))
    zero(1-rootsum+rootprod-(3+sig/L))
# Separated case and last contradictions.
al,be=symbols('alpha beta')
S=al*r*r+be
zero((r*r-n)*(S*S-n)+a*a*n-r*r*(S-al*n/2)**2-n*(a*a+n-be*be)+n*(4+4*al*be+n*al*al)*r*r/4)
for l,P,target in [(1,2*a,-7*a*a),(2,18*a,-R(29,3)*a*a)]:
    zero(-P*a/(l*(l+1))-(2*l+1)*8*a*a/(2*(l+1))-target)
print("All selected symbolic and finite-index checks passed.")
