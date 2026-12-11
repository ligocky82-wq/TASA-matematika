#!/usr/bin/env python3
"""TASA Appendix Z: exact finite prediction and phase geometry (Python 3.10+)."""
import argparse
import json
from fractions import Fraction
from math import gcd, isqrt, prod


def primes_to(n):
    """All generators <= n; no external prime table."""
    if n < 2:
        return []
    b = bytearray(b'\1') * (n + 1)
    b[:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if b[p]:
            b[p*p::p] = b'\0' * ((n-p*p)//p+1)
    return [p for p, bit in enumerate(b) if bit]


def raster(lo, hi, ps, ledger=False):
    """Half-open [lo, hi); b_M or corrected prediction incl. known primes."""
    if not 0 <= lo < hi:
        raise ValueError('Require 0 <= lo < hi')
    b = bytearray(b'\1') * (hi-lo)
    for p in ps:
        k = (-lo) % p
        if k < len(b):
            b[k::p] = b'\0' * ((len(b)-1-k)//p+1)
    if ledger:
        for a in (0, 1):
            if lo <= a < hi:
                b[a-lo] = 0
        for p in ps:
            if lo <= p < hi:
                b[p-lo] = 1
    return b


def next_generator(ps):
    """Least missing prime, for a complete ordered initial generator list."""
    q = ps[-1]+1 if ps else 2
    while any(q % p == 0 for p in ps if p*p <= q):
        q += 1
    return q


def pell_pair(n):
    """P^n e, P=[[3,4],[2,3]], using exact binary composition."""
    if n < 0:
        raise ValueError('Nonnegative index required')
    x,y,u,v = 1,0,3,2
    while n:
        if n & 1:
            x,y = x*u+2*y*v, x*v+y*u
        u,v = u*u+2*v*v, 2*u*v
        n >>= 1
    return x,y


def closing_modulus(n):
    x,y = pell_pair(n)
    return gcd(x-1,y)


def native_bit(a,m):
    """Literal Pell closure test, for small indices only."""
    if a < 1 or m < 1:
        raise ValueError('Positive indices required')
    return int(gcd(closing_modulus(a),closing_modulus(m)) == 2)


def capacity(ps):
    return prod(p-1 for p in ps)


def density(ps):
    return Fraction(capacity(ps), prod(ps))


def geometry(ps, offsets):
    """Exact number of translated configurations per full period (CRT)."""
    return prod(p-len({h % p for h in offsets}) for p in ps)


def transfer(new_ps, offsets):
    """Surviving lifts per occupied parent configuration."""
    return geometry(new_ps, offsets)


def fiber_count(old_m, new_m, x):
    """Enumerative audit of one full CRT fiber; intended for small moduli."""
    if gcd(old_m, new_m) != 1:
        raise ValueError('Moduli must be coprime')
    return sum(gcd(x+t*old_m, old_m*new_m)==1 for t in range(new_m))


def interval_zoom(lo, hi, ps, p):
    """Count in [lo,hi) using the parent and its scaled interval."""
    a,b = (lo+p-1)//p,(hi+p-1)//p
    removed = sum(raster(a,b,ps)) if a < b else 0
    return sum(raster(lo,hi,ps))-removed


def zoom_factor(new_ps, r):
    return prod(p-r for p in new_ps)


def differences(values):
    rows = [list(values)]
    while len(rows[-1]) > 1:
        row = rows[-1]
        rows.append([b-a for a,b in zip(row,row[1:])])
    return rows


def is_prime64(n):
    """Independent deterministic Miller-Rabin for 0 <= n < 2**64."""
    if not 0 <= n < 2**64:
        raise ValueError('Independent deterministic verifier requires n < 2**64')
    if n < 2:
        return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0:
            return n == p
    d, s = n-1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a % n == 0:
            continue
        x = pow(a,d,n)
        if x in (1,n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def analyze(lo, hi, cutoff=None, verify=False, blocks=1, listing=False):
    """No primality oracle in prediction. Reference is optional and separate."""
    if not 0 <= lo < hi or not 1 <= blocks <= hi-lo:
        raise ValueError('Invalid interval or block count')
    if cutoff is None:
        cutoff = isqrt(hi-1)
    if cutoff < 1:
        raise ValueError('Cutoff must be positive')
    ps = primes_to(cutoff)
    q = next_generator(ps)
    b = raster(lo,hi,ps,True)
    count = sum(b)
    result = dict(interval=[lo,hi], addresses=hi-lo, layers=len(ps),
                  last_generator=ps[-1] if ps else None, next_generator=q,
                  guaranteed_through=q*q-1, exact_guarantee=hi-1<q*q,
                  candidates=count, candidate_density=float(Fraction(count,hi-lo)))
    result['global_density_approx'] = prod((p-1)/p for p in ps)
    result['blocks'] = []
    for i in range(blocks):
        a, z = (hi-lo)*i//blocks, (hi-lo)*(i+1)//blocks
        result['blocks'].append(dict(start=lo+a, stop=lo+z, count=sum(b[a:z]),
                                     density=sum(b[a:z])/(z-a)))
    if listing:
        result['predicted_addresses'] = [lo+i for i,v in enumerate(b) if v]
    if verify:
        ref = bytearray(is_prime64(n) for n in range(lo,hi))
        fp = sum(x and not y for x,y in zip(b,ref))
        fn = sum(y and not x for x,y in zip(b,ref))
        total = sum(ref)
        result.update(reference_primes=total, false_positives=fp, false_negatives=fn,
                      precision=(count-fp)/count if count else None,
                      accuracy=1-(fp+fn)/(hi-lo), reference_density=total/(hi-lo),
                      false_positive_examples=[lo+i for i,(x,y) in enumerate(zip(b,ref)) if x and not y][:20])
        for row in result['blocks']:
            a,z = row['start']-lo,row['stop']-lo
            row['reference_count'] = sum(ref[a:z])
            row['density_error'] = (row['count']-row['reference_count'])/(z-a)
    return result


def self_test():
    lo,hi = 1_000_000,1_100_001
    a = analyze(lo,hi,1033,True)
    b = analyze(lo,hi,1039,True)
    assert (a['layers'],a['reference_primes'],a['false_positives'],a['false_negatives']) == (174,7216,3,0)
    assert a['false_positive_examples'] == [1079521,1089911,1091989]
    assert (b['layers'],b['candidates'],b['false_positives'],b['false_negatives']) == (175,7216,0,0)
    assert b['guaranteed_through'] == 1100400
    # Test every address across 445 consecutive first-error boundaries, using
    # an independent prime reference up to 10^7 and a monotone raw raster.
    N=10_000_000
    ref=bytearray(N+1)
    for p in primes_to(N): ref[p]=1
    ps=primes_to(isqrt(N))
    assert len(ps)==446
    # Initial layer has first error 4; each next layer erases all multiples.
    raw=bytearray(b'\1')*(N+1)
    raw[:2]=b'\0\0'
    assert raw[2:4]==ref[2:4]
    boundaries=0
    for p in ps:
        # Every address newly covered since preceding boundary is checked.
        start=4 if boundaries==0 else prev*prev
        end=p*p
        assert raw[start:end]==ref[start:end]
        assert raw[end] and not ref[end]
        raw[p*p::p]=b'\0'*((N-p*p)//p+1)
        boundaries+=1
        prev=p
    assert raw[prev*prev:]==ref[prev*prev:]
    # CRT geometry and complete fibers: compare with enumerated occupancy.
    M,K=30,7*11
    old,new=[2,3,5],[7,11]
    for x in range(M):
        assert fiber_count(M,K,x)==capacity(new)*(gcd(x,M)==1)
    for a0 in range(1,101):
        assert native_bit(a0,M)==int(gcd(a0,M)==1)
    for lo0,hi0 in [(0,50),(20,123),(1000000,1001024)]:
        assert interval_zoom(lo0,hi0,old,7)==sum(raster(lo0,hi0,old+[7]))
    shapes=([0],[0,2],[0,6],[0,2,6],[0,6,12,18])
    for H in shapes:
        direct=sum(all(gcd(x+h,M*K)==1 for h in H) for x in range(M*K))
        assert direct==geometry(old+new,H)==geometry(old,H)*transfer(new,H)
    assert differences([zoom_factor([7,11,13],r) for r in range(5)])[-2]==[-6,-6]
    assert differences([zoom_factor([7,11,13],r) for r in range(5)])[-1]==[0]
    return dict(passed=True, shallow=a, exact=b, boundary_checks=boundaries,
                complete_reference_addresses=N-1, crt_fibers=M, geometry_shapes=len(shapes),
                pell_checks=100, interval_transports=3)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='command',required=True)
    run=sub.add_parser('predict');run.add_argument('lo',type=int);run.add_argument('hi',type=int)
    run.add_argument('--cutoff',type=int);run.add_argument('--verify',action='store_true')
    run.add_argument('--blocks',type=int,default=1);run.add_argument('--list',action='store_true')
    g=sub.add_parser('geometry');g.add_argument('cutoff',type=int);g.add_argument('offsets',nargs='+',type=int)
    t=sub.add_parser('transfer');t.add_argument('old',type=int);t.add_argument('new',type=int)
    t.add_argument('offsets',nargs='*',type=int,default=[0])
    z=sub.add_parser('pell');z.add_argument('a',type=int);z.add_argument('m',type=int)
    sub.add_parser('self-test')
    a=p.parse_args()
    if a.command=='self-test': out=self_test()
    elif a.command=='geometry':
        ps=primes_to(a.cutoff);out=dict(layers=len(ps),period=prod(ps),capacity=capacity(ps),
            global_density=str(density(ps)),offsets=a.offsets,configuration_count=geometry(ps,a.offsets))
    elif a.command=='transfer':
        if not 1<=a.old<=a.new: raise ValueError('Require 1 <= old <= new')
        ps=primes_to(a.new);old=[p for p in ps if p<=a.old];new=[p for p in ps if p>a.old]
        out=dict(old_layers=len(old),new_layers=len(ps),density_factor=str(density(new)),
                 period_factor=prod(new),fiber_count=capacity(new),offsets=a.offsets,
                 old_geometry=geometry(old,a.offsets),new_geometry=geometry(ps,a.offsets),
                 geometry_factor=transfer(new,a.offsets),
                 zoom_differences=differences([zoom_factor(new,r) for r in range(len(new)+2)]) if len(new)<=30 else None)
    elif a.command=='pell': out=dict(a=a.a,m=a.m,pell_bit=native_bit(a.a,a.m),modular_bit=int(gcd(a.a,a.m)==1))
    else: out=analyze(a.lo,a.hi,a.cutoff,a.verify,a.blocks,a.list)
    print(json.dumps(out,indent=2))


if __name__=='__main__': main()
