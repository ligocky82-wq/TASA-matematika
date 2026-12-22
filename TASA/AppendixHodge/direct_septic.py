#!/usr/bin/env python3
"""Exact direct-cycle certificate for the Fermat septic fourfold.

No floating-point calculations or source variety occur. Geometry:
DIRECT-SEPTIC.md. The Hodge-character test is evaluated independently
of coordinate pairings, then compared with the latter.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import argparse
import json

P = 7
N = 3

def balanced(a):
    cnt = Counter(a)
    return all(cnt[j] == cnt[P-j] for j in (1, 2, 3))

def hodge(a):
    return all(sum((t*v) % P for v in a) == 3*P for t in range(1, P))

def orbit(a):
    return {tuple((t*v) % P for v in a) for t in range(1, P)}

def matching(a):
    remaining = list(range(2*N))
    pairs = []
    while remaining:
        i = remaining.pop(0)
        j = next(j for j in remaining if a[i] + a[j] == P)
        remaining.remove(j)
        pairs.append((i, j))
    return pairs

def trace_weight(m):
    return P-1 if m % P == 0 else -1

def trace_vector(b, j, points):
    return [trace_weight(j-sum(x*y for x,y in zip(b,r))) for r in points]

def intersection(r,s):
    m = sum(x == y for x,y in zip(r,s))
    return (1-(1-P)**m)//P

def pell_return(u,v):
    # Inverse of T^4-I, where T is the existing native generator.
    x = Fraction(-2*u+3*v, 4)
    y = Fraction(3*u-4*v, 8)
    start=(x,y)
    for _ in range(4):
        x,y=x+2*y,x+y
    return (x-start[0],y-start[1])

def check():
    chars=list(product(range(1, P), repeat=2*N))
    admissible={a for a in chars if hodge(a)}
    paired={a for a in chars if balanced(a)}
    assert admissible == paired
    assert len(admissible) == 1860
    assert sum(sum(a) == 21 for a in chars) == 4332
    reps=sorted({min(orbit(a)) for a in admissible})
    assert len(reps) == 310
    assert all(len(orbit(a)) == 6 for a in reps)
    assert set().union(*(orbit(a) for a in reps)) == admissible
    pts=list(product(range(P), repeat=N))
    assert len(pts) == 343
    assert {intersection((0,0,0),r) for r in pts} == {0,1,-5,31}

    # Within one pairing, multiplication of each phase by any unit
    # permutes the same intersection matrix. Thus b=(1,1,1) suffices.
    weights=[trace_vector((1,1,1),j,pts) for j in range(P-1)]
    gram_times_weights=[]
    for row in pts:
        g=[intersection(row,col) for col in pts]
        gram_times_weights.append([sum(x*y for x,y in zip(g,w)) for w in weights])
    gram=[[sum(weights[j][r]*gram_times_weights[r][k] for r in range(len(pts)))
           for k in range(P-1)] for j in range(P-1)]
    scale=P**5
    assert gram==[[scale*(P-1 if j==k else -1) for k in range(P-1)] for j in range(P-1)]
    # For every rational orbit construct the actual recipe of six cycles.
    recipes=[]
    for a in reps:
        pairs=matching(a)
        assert sorted(i for pair in pairs for i in pair)==list(range(6))
        assert all(a[i]+a[j]==P for i,j in pairs)
        b=tuple(a[i] for i,j in pairs)
        for j in range(P-1):
            weights_j=trace_vector(b,j,pts)
            assert Counter(weights_j)==Counter({P-1:P**2,-1:(P-1)*P**2})
            assert sum(weights_j)==0
        recipes.append({"character":list(a),"pairs":[list(pair) for pair in pairs],
                        "phase_weights":list(b),"trace_indices":list(range(P-1))})
    assert len(recipes)*(P-1)==1860
    for u,v in product((P-1,-1), repeat=2):
        assert pell_return(u,v)==(u,v)
    print("rational primitive Hodge characters:",len(admissible))
    print("rational orbits:",len(reps))
    print("direct primitive cycles:",len(reps)*(P-1))
    print("same-orbit Gram:",scale,"*(7I-J)")
    print("total middle Hodge rank including hyperplane square:",len(admissible)+1)
    return recipes

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--basis-json", help="Optional explicit basis recipes")
    args=parser.parse_args()
    recipes=check()
    if args.basis_json:
        with open(args.basis_json,"w",encoding="utf-8") as f:
            json.dump({"X":"sum(x_i^7)=0 in P^5","hyperplane_square":True,
                "plane_formula":"x_i=-zeta^r*x_j within each pair",
                "coefficient":"6 if j-sum(b_i*r_i)=0 mod 7; -1 otherwise",
                "orbits":recipes},f,indent=2)
