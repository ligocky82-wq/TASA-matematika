"""Reproduce the exact 405-plane intersection certificate on the Fermat cubic.
A plane is a matching of six coordinate indices and exponents of a sixth root
whose cube is -1. No approximation or external package is used.
"""
from itertools import product

def matchings(xs):
    if not xs:
        yield ()
        return
    a, *tail = xs
    for b in tail:
        for rest in matchings([x for x in tail if x != b]):
            yield ((a, b),) + rest

def intersection_dimension(A, B):
    adj = [[] for _ in range(6)]
    for a, b, e in A+B:
        adj[b].append((a, e))
        adj[a].append((b, -e))
    vals = {}
    dim = 0
    for a in range(6):
        if a in vals:
            continue
        vals[a] = 0
        todo = [a]
        consistent = True
        while todo:
            u = todo.pop()
            for v, e in adj[u]:
                w = (vals[u]+e) % 6
                if v in vals:
                    consistent &= vals[v] == w
                else:
                    vals[v] = w
                    todo.append(v)
        dim += int(consistent)
    return dim-1

def determinant(A):
    a = [r[:] for r in A]
    d, sign = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            j = next((i for i in range(k+1,len(a)) if a[i][k]), None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        c = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                num = a[i][j]*c-a[i][k]*a[k][j]
                assert num % d == 0
                a[i][j] = num//d
            a[i][k] = 0
        d = c
    return sign*a[-1][-1]

def main():
    planes = [tuple((a,b,e) for (a,b),e in zip(m,es))
              for m in matchings(list(range(6)))
              for es in product((1,3,5),repeat=3)]
    assert len(planes) == len(set(planes)) == 405
    numbers = {-1:0, 0:1, 1:-1, 2:3}
    G = [[numbers[intersection_dimension(a,b)] for b in planes] for a in planes]
    assert all(G[i][i] == 3 for i in range(405))
    assert all(G[i][j] == G[j][i] for i in range(405) for j in range(405))
    p = 101
    piv, ids = {}, []
    for i, row in enumerate(G):
        v = [x % p for x in row]
        for j, w in piv.items():
            f = v[j]
            if f:
                v = [(a-f*b) % p for a,b in zip(v,w)]
        j = next((k for k,a in enumerate(v) if a), None)
        if j is not None:
            z = pow(v[j],-1,p)
            piv[j] = [(a*z) % p for a in v]
            ids.append(i)
    assert len(ids) == 21
    det = determinant([[G[i][j] for j in ids] for i in ids])
    assert det == 27
    print("planes=405 rank_mod_101=21 exact_basis_determinant=27")
    print("basis_zero_based_indices=", ids)

if __name__ == "__main__":
    main()
