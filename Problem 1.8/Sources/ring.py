"""Exact arithmetic in Z[w], w^2=-2. Divisor enumeration uses SymPy."""
from itertools import combinations
from math import isqrt
from typing import NamedTuple

class R(NamedTuple):
    x: int
    y: int = 0

    def __add__(a,b):
        if isinstance(b,int): b=R(b)
        return R(a.x+b.x,a.y+b.y)

    __radd__=__add__

    def __neg__(a): return R(-a.x,-a.y)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b

    def __mul__(a,b):
        if isinstance(b,int): b=R(b)
        return R(a.x*b.x-2*a.y*b.y, a.x*b.y+a.y*b.x)

    __rmul__=__mul__

    def norm(a): return a.x*a.x+2*a.y*a.y
    def bar(a): return R(a.x,-a.y)

    def __truediv__(a,b):
        if isinstance(b,int): b=R(b)
        n=b.norm()
        if n==0: raise ZeroDivisionError
        v=a*b.bar()
        if v.x%n or v.y%n: raise NotIntegral
        return R(v.x//n,v.y//n)

    def __repr__(a): return f'({a.x},{a.y})'

class NotIntegral(ArithmeticError): pass

O=R(0)
I=R(1)
w=R(0,1)
def root(z):
    h=isqrt(z.norm())
    if h*h!=z.norm(): return None
    x=isqrt((h+z.x)//2)
    y=isqrt((h-z.x)//4)
    t=R(x, y if z.y>=0 else -y)
    return t if t*t==z else None

def good(z,Q):
    return len(Q)==4 and len({*Q,O})==5 and all(
        root(a*b+z) is not None for a,b in combinations(Q,2))

def gcd(a,b):
    while b!=O:
        v=a*b.bar()
        n=b.norm()
        q=R((2*v.x+n)//(2*n),(2*v.y+n)//(2*n))
        a,b=b,a-b*q
    return a

def divisors(z):
    """Both signs. In the Euclidean ring, split rational primes by a gcd."""
    from sympy import factorint, sqrt_mod
    if z==O: raise ValueError('zero has infinitely many divisors')
    D=[I,-I]
    for p0 in factorint(z.norm()):
        p=int(p0)
        t=sqrt_mod(-2,p)
        if t is None:
            factors=[R(p)]
        elif p==2:
            factors=[w]
        else:
            g=gcd(R(p),R(int(t),1))
            assert g.norm()==p
            factors=[g,g.bar()]
        for g in factors:
            old=D.copy()
            power=I
            while True:
                try: z=z/g
                except NotIntegral: break
                power=power*g
                D.extend(d*power for d in old)
    assert z.norm()==1
    return D

