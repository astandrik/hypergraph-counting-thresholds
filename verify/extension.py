"""Exhaustive and adversarial checks of the matching/extension proposition.

The small search derives all possible closed-row centers by testing all choices.
It then tries every remaining edge subset under the degree cap. No assumption
of product form for the hidden graph is made in counting extensions.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from random import Random


def bits(x):
    while x:
        y=x & -x
        yield y.bit_length()-1
        x-=y


def complete(n):
    return list(combinations(range(n),2))


def cycle(n,offset=0):
    return [tuple(sorted((offset+i,offset+(i+1)%n)))for i in range(n)]


def neighborhoods(size,edges):
    closed=[1<<i for i in range(size)]
    for u,v in edges:
        assert u!=v
        closed[u]|=1<<v
        closed[v]|=1<<u
    return closed


def formula(k,d):
    return (1+Q(1,2**(d-1)))**(k//2)*(1+Q(1,2**d))**(k%2)


def count_forced_centers(n,H):
    # Necessary condition for exact support. Check all candidate centers,
    # forcing each center to have exactly one of the target triples as row.
    rows=[{u,v,n+i}for i,(u,v)in enumerate(H)]
    good=[]
    for z in product(*rows):
        if len(set(z))!=len(z):
            continue
        if all((z[i]in rows[j])==(z[j]in rows[i]) for i,j in combinations(range(len(H)),2)):
            good.append(z)
    return good


def counts(n,H,A,additional):
    m=n+len(H)
    base=[(v,n+i)for i,e in enumerate(H)for v in e]
    cl=neighborhoods(m+A,base+additional)
    p=[0]*(1<<m)
    # Count directly by iterating through all subsets of vertices.
    # A hit at the visible variables must coincide with nonzero count.
    for D in range(1<<(m+A)):
        if all(D&row for row in cl):
            p[D&((1<<m)-1)]+=1
    return p


def triangle():
    H=cycle(3)
    assert count_forced_centers(3,H)==[(3,4,5)]
    valid=[all(S&((1<<u)|(1<<v)|(1<<(i+3))) for i,(u,v) in enumerate(H))
           for S in range(64)]
    tested=accepted=0
    by_size=[]
    for a in range(4):
        allowed=list(combinations([0,1,2]+list(range(6,6+a)),2))
        best=None
        for mask in range(1<<len(allowed)):
            tested+=1
            edges=[allowed[i]for i in bits(mask)]
            deg=Counter(t for e in edges for t in e)
            if any(deg[i]>1 for i in range(3))or any(v>3 for v in deg.values()):continue
            vals=counts(3,H,a,edges)
            if [x>0 for x in vals]!=valid:continue
            accepted+=1
            R=Q(max(vals),min(x for x in vals if x))
            assert R>=formula(1,2)
            if best is None or R<best:best=R
        by_size.append(str(best))
    assert by_size[-1]=='5/4'
    print("Triangle extensions",tested,"remaining graphs, valid",accepted,"optima",by_size)
    # The d=1 exception to the forced-center lemma.
    assert len(count_forced_centers(2,[(0,1)]))==3


def matched(n,H):
    nb=neighborhoods(n,H)
    @lru_cache(None)
    def solve(mask):
        if not mask:return ()
        v=next(bits(mask));other=mask^(1<<v)
        choices=[solve(other)]
        for u in bits(other&nb[v]):
            choices.append(((v,u),)+solve(other^(1<<u)))
        return max(choices,key=len)
    return solve((1<<n)-1)


def lift(n,H):
    m=n+len(H)
    degree=Counter(i for e in H for i in e)
    d=degree[0]
    assert d>=2 and len(degree)==n and set(degree.values())=={d}
    M=matched(n,H)
    exposed=set(range(n))-{i for e in M for i in e}
    assert not any(set(e)<=exposed for e in H)
    edges=[(v,n+i)for i,e in enumerate(H)for v in e]+list(M)
    A=0;u=sorted(exposed)
    for j in range(0,len(u),2):
        group=u[j:j+2]
        z=m+A
        A+=1
        edges+=[(z,v) for v in group]
        for _ in range(d+1-len(group)):
            edges.append((z,m+A));A+=1
    cl=neighborhoods(m+A,edges)
    assert max(s.bit_count()-1 for s in cl)==d+1
    def multiplicity(visible):
        return sum(all((visible|(a<<m)) & s for s in cl)for a in range(1<<A))
    high=multiplicity((1<<m)-1)
    low=multiplicity(sum(1<<i for i in range(n)if i not in exposed))
    assert Q(high,low)==formula(len(exposed),d)
    print("attained","d",d,"n",n,"unmatched",len(exposed),"A",A,"ratio",Q(high,low))


def random_guards():
    # Two triangles, with a maximal or a nonmaximal visible matching.
    # Random auxiliary graphs need not be products of stars.
    n=6
    H=cycle(3)+cycle(3,3)
    m=n+len(H)
    rng=Random(77920)
    success=0
    for _ in range(500):
        hooks=[i for i in range(n)]
        M=[]
        for j in range(2):
            if rng.randrange(2):
                u,v=H[3*j]
                M.append((u,v));hooks.remove(u);hooks.remove(v)
        a=rng.randint(3,7)
        R=M+[(v,m+rng.randrange(a))for v in hooks]
        h=list(combinations(range(m,m+a),2));rng.shuffle(h)
        for pair in h:
            deg=Counter(t for e in R for t in e)
            if max(deg[v]for v in pair)<3 and rng.randrange(3)==0:R.append(pair)
        if max(Counter(t for e in R for t in e).values())>3:continue
        cl=neighborhoods(m+a,[(v,n+i)for i,e in enumerate(H)for v in e]+R)
        def multiplicity(Y):
            return sum(all((Y|(z<<m))&s for s in cl)for z in range(1<<a))
        top=multiplicity((1<<m)-1)
        bottom=multiplicity((1<<n)-1-(1<<2)-(1<<5))
        assert bottom and Q(top,bottom)>=formula(2,2)
        success+=1
    assert success>350
    print("nonproduct auxiliary tests",success)


def main():
    triangle()
    for n in (3,4,5,6,7):
        assert count_forced_centers(n,cycle(n))==[tuple(range(n,2*n))]
    for k in range(1,5):
        lift(3*k,sum((cycle(3,3*i) for i in range(k)),[]))
    lift(4,complete(4))
    lift(13,complete(13))
    # A simple cubic graph with three odd components after deleting vertex zero.
    H=[]
    for j in range(3):
        k=5*j+1
        H+=[(k+a,k+b)for a,b in complete(4)if (a,b)!=(0,1)]
        H+=[(k,k+4),(k+1,k+4),(0,k+4)]
    lift(16,H)
    random_guards()
    for d in range(2,25):
        best=[Q(1)]
        for k in range(1,35):
            best.append(min(best[k-r]*(1+Q(1,2**(d+1-r))) for r in range(1,min(d+1,k)+1)))
            assert best[k]==formula(k,d)
    print("PASS 782 partition optima and all projection tests")


if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled")
    main()
