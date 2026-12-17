"""Adversarial verification of the actual interval evaluator against raw counts.

Run from this directory with python3 -B crosscheck.py. No installation required.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod
from random import Random
from counter import Evaluation, prepare, private_cnf, dominating, approximate

rng = Random(20261217)


def direct(n, supports, fields):
    z = Q(0)
    top = [Q(0)]*n
    for x in range(1<<n):
        w = prod((fields[i] for i in range(n) if x>>i&1),start=Q(1))
        for mask,b in supports:
            if x & mask == mask:
                w *= 1-b
        z += w
        for i in range(n):
            if x>>i&1:
                top[i] += w
    return z,[u/z for u in top]


def support(mask):
    return [i for i in range(mask.bit_length()) if mask>>i&1]


def verify(n, rows, random_field=False, detailed=False):
    weights = ([Q(1)]*n if not random_field else
               [rng.choice([Q(1),Q(1,2),Q(3,7),Q(1,4096)]) for _ in range(n)])
    db = [(support(h),b) for h,b in rows]
    ins = prepare(n,db,weights)
    expected, marg = direct(n,rows,weights)
    state = Evaluation(ins)
    l,h = state.interval(n*n+1)
    assert l == h == expected
    for i in range(n):
        a,b = state.marginal(1<<i,ins.edges,n*n+1,True)
        assert a == b == marg[i]
    assert state.max_child_degree <= max(0,ins.cap()-1)
    if detailed:
        prev = (Q(0),None)
        for budget in range(min(8,n*n+1)):
            a,b = state.interval(budget)
            assert a <= expected <= b
            assert prev[0] <= a and (prev[1] is None or b <= prev[1])
            prev = (a,b)
        eps = Q(1,100)
        a,b,_,_ = approximate(ins,eps)
        assert a <= expected <= b <= (1+eps)*a
        other=prepare(n,list(reversed(db)),weights)
        assert Evaluation(other).interval(n*n+1) == (expected,expected)


def small():
    c=0
    for n in range(1,5):
        options=[(h,Q(1,2)) for h in range(1,1<<n)]
        for size in range(len(options)+1):
            for edges in combinations(options,size):
                verify(n,edges,detailed=c%79==0)
                c+=1
    assert c==32906
    print("All simple mask lists, n = 1 to 4, all root marginals",c,flush=True)
    c=0
    for n in range(1,4):
        choices=[(h,b)for h in range(1,1<<n) for b in (Q(1,8),Q(1,2),Q(9,10))]
        for size in range(5):
            for edges in combinations_with_replacement(choices,size):
                verify(n,edges,random_field=True,detailed=c%81==0)
                c+=1
    assert c==13400
    print("Weighted multisets, n = 1 to 3",c,flush=True)


def hard_cases():
    for n in range(3,8):
        for t in range(7):
            rows=[(1|(rng.randint(1,2**(n-1)-1)<<1),rng.choice(
                [Q(1,2),Q(1,64),Q(201,400),Q(1,10)])) for _ in range(11)]
            if t==0:
                rows=[(2**n-1,Q(1,2))]*11
            v=[(0,Q(1,4))]+rows
            assert prepare(n,[(support(u),b) for u,b in v]).cap()==11
            verify(n,v,random_field=True,detailed=True)
    print("35 irregular and repeated degree-eleven instances passed",flush=True)
    h=private_cnf(6,[[0,1,2,3],[0,1,2,4],[1,2,5]])
    a=Evaluation(h)
    assert a.interval(10)==(53,53)
    assert a.marginal(1,h.edges,10,True)==(Q(25,53),)*2
    # Two superficially plausible substitutions are both wrong.
    assert Q(3,7)**2 != Q(1,7)
    assert Q(13,14)**2 != Q(25,28)
    b=private_cnf(5,[[0],[1,2],[1,3]],1)
    assert Evaluation(b).interval(20)==(10,10)
    for r in [1,2,3,4,5,6]:
        c=private_cnf(r+2,[[0,1,*range(2,r+2)]],r)
        assert Evaluation(c).interval(99)==(2**(r+2)-1,)*2
    assert Evaluation(private_cnf(5,[])).interval(2)==(32,32)
    try:
        private_cnf(2,[[0,1],[1,0]])
        raise AssertionError("original duplicate with no private was accepted")
    except ValueError:
        pass
    assert Evaluation(dominating(0,[])).interval(0)==(1,1)
    assert Evaluation(dominating(3,[])).interval(0)==(1,1)
    try:
        dominating(4,[(0,1),(1,2),(2,3),(3,0)])
        raise AssertionError("cycle without independent representatives accepted")
    except ValueError:
        pass
    n=150
    # Root variable in eleven long overlapping edges. Enough to certify
    # accuracy with a small budget without ever enumerating the assignments.
    c=prepare(n,[(range(n),Q(1,2))]*11)
    a,b,L,count=approximate(c,Q(1,10**12))
    expected=Q(2**n-1)+Q(1,2**11)
    assert a<=expected<=b<=(1+Q(1,10**12))*a and L==1 and a<b
    print("Overlaps, singletons, unused variables and negative controls passed")
    print("150 variables, 11 copies of one long scope, budget",L,"nodes",count.nodes)
    # Check the graph potential counterexample. The children have odds 7/8.
    x=Q(7,15)
    T=(1-x*x/2)**10
    graph=(20*x*x/(2-x*x))**2*(1-x)*(1-x/2)/x*T/((1+T)*(1+T/2))
    assert graph > Q(104,100)**2
    print("Graph-only potential has squared derivative sum",float(graph),flush=True)


def raw_graphs():
    nall=good=0
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for g in range(1<<len(pairs)):
            edges=[e for j,e in enumerate(pairs) if g>>j&1]
            nall+=1
            try:
                s=dominating(n,edges)
            except ValueError:
                continue
            good+=1
            # Count using unions of neighborhoods of selected vertices.
            nb=[1<<i for i in range(n)]
            for i,j in edges:
                nb[i]|=1<<j
                nb[j]|=1<<i
            union=[0]*(1<<n)
            for a in range(1,1<<n):
                union[a]=union[a&(a-1)] | nb[(a&-a).bit_length()-1]
            expected=union.count((1<<n)-1)
            assert Evaluation(s).interval(n*n+1)==(expected,)*2
    assert (nall,good)==(33867,20128)
    print("All graph inputs and applicable inputs",nall,good,flush=True)


if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled")
    hard_cases()
    small()
    raw_graphs()
    print("PASS")
