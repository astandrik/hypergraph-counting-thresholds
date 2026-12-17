"""Independent rational enclosures and counterexamples for prior comparison criteria."""
from fractions import Fraction as Q
from general_check import ln, exp, threshold, gap


def down(z):
    scale = 10**17
    return Q((z*scale).__floor__(),scale)


def up(z):
    scale = 10**17
    return Q((z*scale).__ceil__(),scale)


def logbounds(q):
    # Avoid raising very large rational denominators in the log series.
    if q < 1:
        a,b=logbounds(1/q)
        return -b,-a
    return down(ln(down(q))[0]),up(ln(up(q))[1])


def tune(d):
    a,z=Q(0),Q(1)
    for _ in range(68):
        t=(a+z)/2
        if t**(d+1)+(d+1)*t<d:
            a=t
        else:
            z=t
    lo,hi=down(a**d),up(z**d)
    xl,xh=lo/(1+lo),hi/(1+hi)
    return (down(2/(1-2*xl+Q(1,d))+logbounds(lo)[0]),
            up(2/(1-2*xh+Q(1,d))+logbounds(hi)[1]))


def hypertree():
    # One parent edge makes the central query a non-root.
    d=374
    b=Q(1,64)
    r=(1-b/4)**42
    x=r/(1+r)
    P=x*x
    z=b*P
    # 2d terminals below the center, 84 leaves per terminal, plus a parent triple.
    assert 1+2*d+2*d*84+2==63583 and d+1==375
    assert Q(1,64)<threshold(d)[0]
    T=(1-z)**d
    lT,uT=down(T),up(T)
    pLo,pHi=logbounds(1/P)
    hLo=(1+lT)*logbounds(1+1/uT)[0]
    hHi=(1+uT)*logbounds(1+1/lT)[1]
    g=d*z/(1-z)
    l1,u1=g*pLo/hHi,g*pHi/hLo
    assert Q(10005558,10**7)<l1<u1<Q(10005559,10**7)
    # The absolute row sum in the usual pair-model potential, squared.
    v2=4*g*g*(1-x)*(1-b*x)/x
    l2=v2*lT/((1+uT)*(1+(1-b)*uT))
    u2=v2*uT/((1+lT)*(1+(1-b)*lT))
    assert Q(11190,10000)**2 <l2<u2< Q(11191,10000)**2
    cl,cu=tune(d)
    rl,ru=logbounds(1/r)
    sl,su=logbounds(1/T)
    l3=2*g*(1-x)*(cl+rl)/(cu+su)
    u3=2*g*(1-x)*(cu+ru)/(cl+sl)
    assert Q(926866,10**6)<l3<u3<Q(926867,10**6)
    print("root degree 375, non-root test, nodes 63583, b = 1/64")
    print("log-log > 1.0005558, graph potential > 1.1190, shifted < 0.926867")
    # The same penalty and degree do NOT admit an unrestricted field assertion.
    field=Q(128,127)**374
    assert field>1 and field*(1-b/2)**374==1 and d*b/(4-2*b)>1
    print("above-unit field counterexample passed")


def old_cutoffs():
    # Interval of u is [0, -d log(1-b)]. Convexity gives a global supporting line.
    base=[(10,24940),(21,22832),(45,21759),(92,21320),(186,21110),(373,21020)]
    for k,(d,m) in enumerate(base,start=1):
        P=Q(m,100000)
        b=Q(1,2**k)
        assert d*b>exp(Q(1)-Q(1,d))[1]
        g,_,dl,du=gap(d,b,P)
        u=d*ln(1/(1-b*P))[1]
        full=d*ln(1/(1-b))[1]
        floor=g-max(Q(0),u*du)+min(Q(0),full*dl)
        assert floor>0
        print("old scalar certificate r",k,"degree",d+1,"uniform lower",float(floor))


def old_coordinate():
    # At the graph critical point, F'_d = 2-(1+1/d) H(s).
    # These checks corroborate a sign change. Nonvanishing for all integer
    # degrees in the proof uses Hermite-Lindemann, not interpolation here.
    for d,sign in ((30,-1),(31,1)):
        a,b=Q(0),Q(1)
        for _ in range(60):
            t=(a+b)/2
            if t**(d+1)+(d+1)*t<d:
                a=t
            else:
                b=t
        l,h=down(a**d),up(b**d)
        lower=2-(1+Q(1,d))*(1+h)*logbounds(1+1/l)[1]
        upper=2-(1+Q(1,d))*(1+l)*logbounds(1+1/h)[0]
        assert lower<=upper and (lower>0 if sign==1 else upper<0)
        print("derivative at graph boundary d =",d,round(float(lower),9),round(float(upper),9))


if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled")
    hypertree()
    old_coordinate()
    old_cutoffs()
    print("PASS")
