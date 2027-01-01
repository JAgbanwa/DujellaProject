"""Finite orbit test for the exceptional conic, and exact tests of examples.

Run python conic.py A B for n=A+B*w. A negative answer here concerns
ONLY family (1). See the paper for the rest of the decision procedure.
"""
from math import isqrt
from itertools import combinations
import sys
import csv
from pathlib import Path
from ring import R, O, I, w, NotIntegral, good, root, divisors

def step(x,y):
    # Multiplication by 5+2*w*(2*omega-1), in the basis (1,omega).
    return (5-2*w)*x-4*w*y, 4*w*x+(5+2*w)*y

def form(x,y):
    return x*x+x*y+y*y

def quick_exclusion(n):
    if n.x%4 or n.y%4:
        return True
    m=n/4
    return m.x%2==m.y%2==1

def points(bound):
    for u in range(-bound,bound+1):
        m=isqrt((bound**2-u*u)//2)
        for v in range(-m,m+1):
            yield R(u,v)

def seeds(L):
    # (E+|L|)/sqrt(3) < 7+floor(|L|). The upper bound is integral.
    for x in points(7+isqrt(L.norm())):
        r=root(4*L-3*x*x)
        if r is None: continue
        for t in (r,-r) if r!=O else (r,):
            try: y=(t-x)/2
            except NotIntegral: continue
            assert form(x,y)==L
            yield x,y

def integral(n,a,x,y):
    try:
        return (x*x-n)/a,(y*y-n)/a,(x*y+n/2)/a
    except NotIntegral:
        return None

def reduce_mod(u,a):
    # The pair of coordinates of u*bar(a) modulo N(a) labels u modulo a.
    v=u*a.bar()
    return v.x%a.norm(),v.y%a.norm()

def check_orbit(n,a,x,y):
    assert form(x,y)==a*a+3*(n/4)!=O
    first=reduce_mod(x,a),reduce_mod(y,a)
    found=False
    while True:
        data=integral(n,a,x,y)
        if data is not None:
            found=True
            b,c,h=data
            d=b+c+2*h
            Q=(a,b,c,d)
            roots=(x,y,x+y,h,b+h,c+h)
            assert all(p*q+n==r*r for (p,q),r in zip(combinations(Q,2),roots))
            if len({O,*Q})==5:
                assert good(n,Q)
                return Q,roots
        x,y=step(x,y)
        if not found and (reduce_mod(x,a),reduce_mod(y,a))==first:
            return None
        # If any integral residue occurs it recurs periodically. Only
        # finitely many of its iterates can have repeated or zero entries.

def solve(n):
    if n==O: raise ValueError("This test is for nonzero n. Use (1,4,9,16) at zero.")
    if quick_exclusion(n): return None
    for a in sorted(divisors(3*n*n),key=lambda a:(a.norm(),-a.x,-a.y)):
        L=a*a+3*(n/4)
        if L==O: continue
        for x,y in seeds(L):
            result=check_orbit(n,a,x,y)
            if result is not None:
                return result
    return None

def self_test():
    if not __debug__: raise RuntimeError("Run without -O.")
    n=R(8)
    assert root(n) is None
    x,y=I,R(2)
    last=0
    for i in range(1,101):
        x,y=step(x,y)
        assert form(x,y)==R(7)
        b,c,h=integral(n,I,x,y)
        Q=I,b,c,b+c+2*h
        if i==1:
            assert Q==(I,R(-183,-100),R(-36,160),R(209,-60))
            print("n=8, first quadruple:",Q)
            print("Pair roots:",(x,y,x+y,h,b+h,c+h))
        assert good(n,Q)
        top=max(q.norm() for q in Q)
        assert top>last
        last=top
    print("Verified 100 consecutive quadruples with increasing maximum norm.")
    for m in (n,R(8)*w*w,R(8)*(I+w)*(I+w)):
        result=solve(m)
        assert result is not None and good(m,result[0])
        print("Orbit test, n =",m,"witness",result[0])
    with Path(__file__).with_name('residual.csv').open() as f:
        rows=list(csv.DictReader(f))
    seen=set()
    for row in rows:
        a,b=int(row["A"]),int(row["B"])
        v=R(a,b)
        assert v.norm()==int(row['norm']) and root(v) is None
        assert quick_exclusion(v) and quick_exclusion(v.bar())
        assert solve(v) is None
        seen.update((v,v.bar()))
    assert len(rows)==159 and len(seen)==315
    print('Conic excluded for 159 representatives (315 with conjugates).')
    print('No conclusion here about quadruples outside family (1).')

if __name__=="__main__":
    if len(sys.argv)==1: self_test()
    elif len(sys.argv)==3:
        n=R(int(sys.argv[1]),int(sys.argv[2]))
        ans=solve(n)
        if ans is None:
            print("No witnesses in family (1). Other witnesses are not tested.")
        else:
            print("Witness from family (1):",ans[0])
            print("Six square roots in pair order:",ans[1])
    else: raise SystemExit('Usage: python conic.py [A B]')
