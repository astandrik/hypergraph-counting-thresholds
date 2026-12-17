"""Certificates for the tree cutoff, arity domination, and the comparison with Li-Xie.

Only integer and rational arithmetic enters the assertions. Floats in print statements
are display values. No optimization over a grid is used to decide an inequality.
"""
from fractions import Fraction as Q
from math import factorial


def ln(r):
    r = Q(r)
    assert 1 <= r <= 8
    z = (r-1)/(r+1)
    n = 48
    lo = sum(2*z**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def exp(z):
    z = Q(z)
    assert 0 <= z <= 4
    n = 21
    lo = sum(z**i/factorial(i) for i in range(n))
    return lo, lo+z**n/factorial(n)/(1-z/(n+1))


def threshold(d):
    lo, hi = Q(0), Q(1)
    for _ in range(34):
        t = (lo+hi)/2
        if t**(d+1)+(d+1)*t < d:
            lo = t
        else:
            hi = t
    assert lo**(d+1)+(d+1)*lo < d < hi**(d+1)+(d+1)*hi
    return (1-hi)*(1+hi**(-d)), (1-lo)*(1+lo**(-d))


def endpoints():
    l2,u2 = ln(2)
    l3,u3 = ln(3)
    for c,amin,slack,cap,floor in [
            (Q(5,4),514,2,177,190),(Q(27,10),79,48,456,462)]:
        bl,bu = 1+(l2+c)/3, 1+(u2+c)/3
        al,au = 2*(l2+c)/3 - bu*u3, 2*(u2+c)/3 - bl*l3
        m = bu/exp(1+(1-2*au)/bu)[0]
        v = (Q(3,4)*(l3+c)-1)/4
        assert Q(2,3)*(l2+c) > 1 and 0 < bl and au < -Q(amin,1000)
        assert al+bl*l2 > c/2 + Q(slack,1000)
        assert m < Q(cap,1000) < Q(floor,1000) < v
        print("shift",c,"right minus left exceeds",Q(floor-cap,1000))
    lo,hi = Q(116,100),Q(128,100)
    assert 5*(exp(lo/5)[1]-1) < 1 + 1/exp(lo)[1]
    assert hi > 1 + 1/exp(hi)[0]
    xmin,xmax = Q(217,1000),Q(239,1000)
    assert xmin < 1/(1+exp(hi)[1]) and 1/(1+exp(lo)[0]) < xmax
    assert Q(5,4) < 2/(1-2*xmin+Q(1,5))-hi
    assert 2/(1-2*xmax)-lo < Q(27,10)
    assert Q(4,5)**5 > Q(1,4)
    r = Q(8,25)
    assert Q(3,2) + ln(1/r)[1] < 2*(1+r)
    assert 2*r-ln(1+r)[0] < Q(3,8)


def gap(d,b,P):
    # F(P) = H(-d log(1-bP)) - d g(-log(1-bP)).
    a = 1-b*P
    r = a**d
    assert 0 < r < 1
    # Reduce sizes of fractions before evaluating logs. Enclosures are outward.
    scale = 10**14
    rl = Q(int(r*scale), scale)
    ru = rl+Q(1,scale)
    assert rl <= r < ru
    hl = ln(1+1/ru)[0]
    hu = ln(1+1/rl)[1]
    gl,gu = ln(1/P)
    ymin = (1+rl)*hl - d*(1/a-1)*gu
    ymax = (1+ru)*hu - d*(1/a-1)*gl
    # derivative with respect to aggregate cost u = -d log a
    dl = 2-ru*hu-gu/a
    du = 2-rl*hl-gl/a
    return ymin,ymax,dl,du


def comparison():
    d,b,P = 10,Q(1,2),Q(1247,5000)
    g,_,l,h = gap(d,b,P)
    upper = d * ln(1/(1-b*P))[1]
    assert upper < Q(4,3)
    assert g > Q(116,100000) and 0 < l <= h < Q(31,1000000)
    assert g-upper*h > Q(11,10000)
    print("Li-Xie scalar gap at degree 11, half penalty: uniform lower 0.0011")
    for d,b,P,margin in [(10,Q(201,400),Q(1,4),Q(59,10000)),
                         (374,Q(1,64),Q(21,100),Q(1,1000))]:
        lo,hi,_,_ = gap(d,b,P)
        assert hi < -margin
        assert b < threshold(d)[0]
        print("outside earlier scalar criterion",d+1,b,P,"gap <",float(hi),
              "tree ceiling >",float(threshold(d)[0]))


def main():
    endpoints()
    for r,d in enumerate([10,21,45,92,186,374],start=1):
        lo,_ = threshold(d)
        _,hi = threshold(d+1)
        assert lo > Q(1,2**r) > hi
        print("private",r,"easy <= ",d+1,"hard >= ",d+2,
              "b bracket",float(hi),float(lo))
    comparison()
    print("PASS all rational certificates")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
