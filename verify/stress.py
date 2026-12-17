"""Counterexample-oriented checks of the transfer. No claim about Gibbs phases
of the structural test blocks. All assertions are exact.
"""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import comb
from wiring import regularize, simulate


def signed_triples():
    bits = (0,1)
    for x in product(bits,repeat=3):
        for signs in product(bits,repeat=3):
            y = [a^b for a,b in zip(x,signs)]
            cut = baseline = 0
            for i,j in ((0,1),(0,2),(1,2)):
                if signs[i] == signs[j]:
                    cut += x[i] ^ x[j]
                else:
                    baseline += 1
                    cut += max((x[i]^a)+(x[j]^a) for a in bits)
            assert cut == baseline+2*int(len(set(y))>1)
            best = max(int(len({y[0],y[1],t})>1)+int(len({1-t,y[2],0})>1)
                       for t in bits)
            assert best == 1+int(any(y))
    print("64 signed triples and all local NAE choices passed")


def symmetric_block(n, edges, k):
    host,D=regularize(n,edges)
    t=2*n
    assert D%3==0 and D*k%6==0
    order=max(120,4*D*k)
    # A simple 12-regular base and its bipartite double cover. The twelve
    # directed shifts are perfect matching colors before deletions.
    shifts=[*range(1,7),*range(-6,0)]
    keep=1
    used=set()
    removed=set()
    for h in range(1,7):
        for _ in range(D*k//6):
            u=next(x for x in range(order) if x not in used and (x+h)%order not in used)
            v=(u+h)%order
            used.update([u,v])
            removed.update([(u,v),(v,u)])
    assert len(used)==len(removed)==2*D*k
    sub={h:{(i,(i+h)%order) for i in range(order)} for h in shifts}
    assert all(len(m & removed)==D*k//6 for m in sub.values())
    internal=set.union(*sub.values()) - removed
    A={i for i,j in sub[keep]&removed}
    B={j for i,j in sub[keep]&removed}
    j=len(A)
    assert len(B)==j==D*k//6 and j>2*k
    matching=set()
    graph=set()

    def add_edge(x,y,match=False):
        a=tuple(sorted((x,y)))
        assert x!=y and a not in graph
        graph.add(a)
        if match:
            matching.add(a)

    for w in range(t):
        for i,h in internal:
            add_edge((w,0,i),(w,1,h),(i,h) in sub[keep])
    required={0:A,1:B}
    free={(w,s):sorted(used-required[s]) for w in range(t) for s in (0,1)}
    reserved={(w,s):sorted(required[s]) for w in range(n) for s in (0,1)}
    all_ports=Counter()
    bundle_orders=Counter()
    for m,(u,v) in enumerate(host):
        if v<u:u,v=v,u
        for s in (0,1):
            count=0
            for _ in range(2*k):
                use=v==u+n and bool(reserved[u,s])
                if use:
                    x=y=reserved[u,s].pop()
                    count+=1
                else:
                    x=free[u,s].pop()
                    y=free[v,s].pop()
                add_edge((u,s,x),(v,s,y),use)
                all_ports.update([(u,s,x),(v,s,y)])
            if count:
                bundle_orders[u,s]+=1
    assert all(x>=2 for x in bundle_orders.values()) and len(bundle_orders)==2*n
    assert not any(free.values()) and not any(reserved.values())
    assert len(all_ports)==t*4*D*k and set(all_ports.values())=={1}
    degree=Counter(a for e in graph for a in e)
    coverage=Counter(a for e in matching for a in e)
    N=t*2*order
    assert len(coverage)==len(degree)==N
    assert set(degree.values())=={12} and set(coverage.values())=={1}
    assert len(graph)==6*N and len(matching)==N//2 and matching<=graph

    # Actually form the final simple graph. Every degree-two row is different.
    adj={x:set() for x in degree}
    for i,(u,v) in enumerate(sorted(graph)):
        adj[i]={u,v}
        adj[u].add(i)
        adj[v].add(i)
        if (u,v) in matching:
            adj[u].add(v)
            adj[v].add(u)
    assert len(adj)==7*N and all(len(adj[v])==13 for v in degree)
    assert all(len(adj[i])==2 for i in range(len(graph)))
    assert all(any(type(i) is int and (adj[i]-{v}) <= adj[v] for i in adj[v]) for v in degree)
    print("symmetric double cover, k =", k, "D =",D,"j =",j,"one quota =",2*k)
    print("host",t,"spin vertices",N,"matching",len(matching),"domination vertices",len(adj))


def main():
    signed_triples()
    edges=[(0,i) for i in range(1,6)]
    assert simulate(6,edges,5)>10
    symmetric_block(6,edges,2)
    # A 12-regular input lacking a perfect matching is important:
    # using arbitrary regular hardness without inspecting the host would not suffice.
    assert 13%2==1 and 2*comb(13,2)==13*12
    assert Fraction(9,32)*16>3 and Fraction(5,4)*3<16
    print("PASS")


if __name__=="__main__":
    if not __debug__:raise SystemExit("Require assertions")
    main()
