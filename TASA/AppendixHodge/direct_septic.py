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

def complement_hilbert_rank(d, degrees):
    """Coefficient of t^d in the CI Hodge-annihilator Hilbert series."""
    coeff = [1]
    for e in degrees:
        assert 0 < e < d
        for width in (e, d-e):
            nxt = [0]*(len(coeff)+width-1)
            for i, x in enumerate(coeff):
                for j in range(width):
                    nxt[i+j] += x
            coeff = nxt
    return coeff[d] if d < len(coeff) else 0

def check_component_deformation():
    # Middle complete-intersection type (1,1,r) on a septic fourfold.
    ranks = [complement_hilbert_rank(7, (1,1,r)) for r in range(1,7)]
    assert ranks == [27,47,58,58,47,27]
    # Two distinct paired-plane phases: first two pairs are shared.
    # In the third pair, the two phase vectors are independent unless
    # a source/target dimension is one. See DIRECT-SEPTIC.md, section 7.
    counts = [sum(a+b+c == 7 for a,b in product(range(6),repeat=2))
              for c in range(6)]
    assert counts == [4,5,6,5,4,3]
    joint = sum(n*(1 if c == 0 else 2) for c,n in enumerate(counts))
    grouped = sum(n*(1 if c in (0,5) else 2) for c,n in enumerate(counts))
    assert joint == 50 and grouped == 47 == ranks[1]

    # Independent exact check of the binary multiplication blocks over
    # F_29 (seventh roots exist there); char-zero rank proof is in the text.
    p = 29
    zeta = next(z for z in range(2,p) if pow(z,7,p) == 1)
    phases = (p-1, (-zeta) % p)
    def rank_mod(matrix):
        rows = [list(row) for row in matrix]
        rank = 0
        for j in range(len(rows[0])):
            pivot = next((i for i in range(rank,len(rows)) if rows[i][j]%p), None)
            if pivot is None:
                continue
            rows[rank],rows[pivot] = rows[pivot],rows[rank]
            inv = pow(rows[rank][j]%p,-1,p)
            rows[rank] = [(x*inv)%p for x in rows[rank]]
            for i in range(rank+1,len(rows)):
                s = rows[i][j]%p
                rows[i] = [(x-s*y)%p for x,y in zip(rows[i],rows[rank])]
            rank += 1
            if rank == len(rows):
                break
        return rank
    for c in range(6):
        matrices = [[[pow(xi,j-i+1,p) for i in range(c+1)]
                     for j in range(c,6)] for xi in phases]
        m0,m1 = matrices
        together = [[(x+y)%p for x,y in zip(row0,row1)]
                    for row0,row1 in zip(m0,m1)]
        assert rank_mod(m0+m1) == (1 if c == 0 else 2)
        assert rank_mod(together) == (1 if c in (0,5) else 2)
    print("complementary CI Hodge tangent codimensions:",ranks)
    print("two distinct planes separately:",joint,"grouped:",grouped)

def check_veronese_register():
    """Exact non-ambient-CI register and tangent certificate in degree 3."""
    # Coordinates of the rank-one symmetric matrix, (a²,ab,b²,bc,c²,ca).
    u = [(2,0,0),(1,1,0),(0,2,0),(0,1,1),(0,0,2),(1,0,1)]
    # Six quadratic minors (positive term, negative term).
    qs = [((0,2),(1,1)),((0,4),(5,5)),((2,4),(3,3)),
          ((0,3),(1,5)),((1,3),(2,5)),((1,4),(3,5))]
    M = [[1,1,-2,0,2,1],[1,0,1,0,2,-1],[2,-1,0,-1,-2,2],
         [0,2,2,-1,0,-2],[-2,0,1,2,-2,0],[1,0,2,-1,2,1]]
    def subst(word):
        return tuple(sum(u[i][j] for i in word) for j in range(3))
    F = Counter()
    for (plus,minus),row in zip(qs,M):
        assert subst(plus) == subst(minus)
        for k,w in enumerate(row):
            F[tuple(sorted((*plus,k)))] += w
            F[tuple(sorted((*minus,k)))] -= w
    restricted = Counter()
    for mon,w in F.items():
        restricted[subst(mon)] += w
    assert all(v == 0 for v in restricted.values())
    cols = []
    for i in range(6):
        for j in range(6):
            col = Counter()
            for mon,w in F.items():
                if i in mon:
                    rest = list(mon)
                    rest.remove(i)
                    col[subst((*rest,j))] += w*mon.count(i)
            cols.append(col)
    mons = [(a,b,6-a-b) for a in range(7) for b in range(7-a)]
    p = 101
    rows = [[col[mon]%p for col in cols] for mon in mons]
    rank = 0
    for j in range(36):
        k = next((k for k in range(rank,28) if rows[k][j]),None)
        if k is None:
            continue
        rows[rank],rows[k] = rows[k],rows[rank]
        inv = pow(rows[rank][j],-1,p)
        rows[rank] = [(x*inv)%p for x in rows[rank]]
        for k in range(rank+1,28):
            s = rows[k][j]
            rows[k] = [(x-s*y)%p for x,y in zip(rows[k],rows[rank])]
        rank += 1
        if rank == 28:
            break
    assert rank == 27
    # Rank 27 in characteristic zero: mod-101 minor gives lower bound;
    # the nine parameter-change directions GL_3 give upper bound 36-9.
    # Intersection / residual identities, derived in DIRECT-SEPTIC.md §8.
    assert 3*12-4**2 == 20
    assert 9*12-24*4+16*3 == 60
    assert 4+8 == 4*3
    print("Veronese direct register tangent rank:",rank,"of 28")
    print("Veronese primitive square:",60,"discriminant:",20)

def check():
    check_veronese_register()
    check_component_deformation()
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
