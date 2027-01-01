"""Finite witness check at a supplied radius, as in the draft's last page.

A zero count at a trial radius says nothing about larger witnesses.
This file does not compute the bound from the descent.
"""
from conic import points
from ring import R, O, root, good
from itertools import combinations
import sys

def adjacency(n,radius):
    if radius<1: raise ValueError("radius must be positive")
    V=[p for p in points(radius) if p!=O]
    G={u:set() for u in V}
    for u,v in combinations(V,2):
        if root(u*v+n) is not None:
            G[u].add(v)
            G[v].add(u)
    return G

def criterion(n,radius):
    G=adjacency(n,radius)
    score=0
    first=None
    for i,neighbors in G.items():
        for j in neighbors:
            common=neighbors & G[j]
            for k in common:
                last=G[k] & common
                score+=len(last)
                if last and first is None:
                    first=i,j,k,min(last)
                    assert good(n,first)
    assert score%24==0
    return score,first

def self_test():
    for n,radius in [(R(0),3),(R(-1),4),(R(1),4),(R(8),5),(R(-1,1),4)]:
        score,witness=criterion(n,radius)
        V=[p for p in points(radius) if p!=O]
        actual=sum(good(n,q) for q in combinations(V,4))
        assert score==24*actual
        print(n,"radius",radius,"score",score,"quadruples",actual)
    n=R(8)
    score,witness=criterion(n,10)
    assert witness and good(n,witness)
    print(n,"radius 10, score",score,"quadruples",score//24,"one witness",witness)

if __name__=="__main__":
    if len(sys.argv)==1: self_test()
    elif len(sys.argv)==4:
        a,b,radius=map(int,sys.argv[1:])
        score,witness=criterion(R(a,b),radius)
        print("Quadruples in supplied disk:",score//24)
        if witness: print("Witness:",witness)
        else: print("No conclusion outside this disk.")
    else: raise SystemExit("Usage: python graph.py [A B radius]")
