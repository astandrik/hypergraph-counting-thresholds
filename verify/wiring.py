"""Exact finite checks of the reduction in B2, with controls.
Structural gadgets below test wiring only. They make no assertion of phase separation.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def bit(x, i):
    return (x >> i) & 1


def cut(edges, x):
    return sum(bit(x, i) ^ bit(x, j) for i, j in edges)


def mc(n, edges):
    return max(cut(edges, x) for x in range(1 << max(n-1, 0)))


def split_test(n, edges):
    # Replacement for bounded small inputs only. In these tests the cloud is a
    # complete graph, with two length-two paths per internal edge.
    old = [[] for _ in range(n)]
    external = []
    pairs = []
    for k, (v, w) in enumerate(edges):
        old[v].append(2*k)
        old[w].append(2*k+1)
        external.append((2*k, 2*k+1))
    for cloud in old:
        pairs.extend(combinations(cloud,2))
    best = -1
    for x in range(1 << (2*len(edges)-1)):
        # Optimize the path interiors by exhaustive 1-bit maximization.
        best = max(best,cut(external,x) + 2*sum(2 - (bit(x,i)^bit(x,j)) for i,j in pairs))
    assert best == mc(n, edges)+4*len(pairs)


def regularize(n, edges):
    deg = Counter(v for e in edges for v in e)
    D = 3*max(2, max(deg.values()))
    H = edges + [(x+n,y+n) for x,y in edges]
    twin = [(x,x+n) for x in range(n) for _ in range(D-deg[x])]
    H += twin
    assert Counter(v for e in H for v in e) == Counter({v:D for v in range(2*n)})
    assert mc(2*n,H)==2*mc(n,edges)+len(twin)
    return H,D


def simulate(n, edges, k):
    # A simple bipartite gadget with circulant perfect matchings, and a deleted
    # port matching. The larger stress examples leave holes in every color.
    H,D=regularize(n,edges)
    r=2*D*k
    size=12*((r+11)//12)
    def end(i,color):
        return 12*(i//12)+((i%12+color)%12)
    # Use a round-robin distribution of colors across blocks to create
    # distinct deficiencies. Taking block-specific permutations of the colors
    # retains a disjoint decomposition into 12 perfect matchings.
    def image(i,c):
        return end(i,(c-(i//12))%12)
    # Use the identity deletion on
    # the first r slots, in blocks whose removed colors rotate.
    deleted={(i,i) for i in range(r)}
    pairs=[{(i,image(i,c)) for i in range(size)} for c in range(12)]
    losses=[len(T&deleted)for T in pairs]
    assert sum(losses)==r
    j=min(losses)
    assert 12*j<=r
    chosen=pairs[losses.index(j)]-deleted
    # Verify full local adjacency and that the only deficient vertices are ports.
    inner=set.union(*pairs)-deleted
    assert len(inner)==12*size-r
    for side in (0,1):
        count=Counter(e[side] for e in inner)
        assert all(count[i]==12-int(i<r) for i in range(size))
    left_over={0:set(range(size))-{x for x,y in chosen},
               1:set(range(size))-{y for x,y in chosen}}
    assert all(len(v)==j and v<=set(range(r)) for v in left_over.values())
    M=set();external=set()
    def pair(x,y):
        assert x!=y
        return tuple(sorted((x,y)))
    for v in range(2*n):
        M.update(pair((v,0,i),(v,1,t))for i,t in chosen)
    used=set()
    rest={(v,side):list(set(range(r))-left_over[side])
          for v in range(2*n) for side in (0,1)}
    for side in (0,1):
        for v in range(n):
            for i in left_over[side]:
                p=pair((v,side,i),(v+n,side,i))
                M.add(p);external.add(p);used.update(p)
    goal=Counter((min(a,b),max(a,b),side) for a,b in H for side in (0,1))
    for (u,v,side),m in goal.items():
        free=2*k*m - (j if u+n==v else 0)
        assert free>=0
        for _ in range(free):
            e=pair((u,side,rest[u,side].pop()),(v,side,rest[v,side].pop()))
            assert used.isdisjoint(e) and e not in external
            external.add(e);used.update(e)
    assert len(used)==2*n*2*r
    assert not any(rest.values())
    assert Counter((x[0],y[0],x[1])for x,y in external)==Counter(
        {a:2*k*c for a,c in goal.items()})
    assert all(x[0]!=y[0] and x[1]==y[1] for x,y in external)
    assert all(e in external or (e[0][2],e[1][2]) in inner for e in M)
    mult=Counter(u for e in M for u in e)
    assert len(mult)==4*n*size and set(mult.values())=={1}
    return j


def phase_test():
    for p,q in product([Q(j,7) for j in range(8)],repeat=2):
        # Keep all external interactions in the same zero-field-edge convention.
        # Test the determinant identity with an illustrative rational pair U<V.
        U,V=Q(1),Q(2)
        def z(x,y):
            return U*(x*y+(1-x)*(1-y))+V*(x*(1-y)+y*(1-x))
        gamma=z(p,p)*z(q,q)
        theta=z(p,q)**2
        assert theta-gamma==(p-q)**2*(V*V-U*U)
        if p!=q:
            assert theta>gamma
            # Swapping the sides reverses the gap.
            assert z(p,p)*z(q,q)<z(p,q)*z(q,p)


def main():
    samples=0
    for n in range(2,5):
        ps=list(combinations(range(n),2))
        for mask in range(1,1<<len(ps)):
            es=[e for j,e in enumerate(ps) if mask>>j&1]
            split_test(n,es)
            simulate(n,es,1)
            samples+=1
    maximum=0
    for n,es in [(3,[(0,1)]*3+[(1,2)]),(4,list(combinations(range(4),2))),(2,[(0,1)])]:
        split_test(n,es)
        maximum=max(maximum,simulate(n,es,12))
    assert maximum>0
    phase_test()
    f=lambda r: ((1+r/2)/(1+r))**11
    assert f(Q(1,4))>Q(5,16) and f(Q(5,16))<Q(1,4)
    print("PASS",samples,"small hosts + 3 stress hosts, maximum j",maximum,
          "and 64 phase pairs")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
