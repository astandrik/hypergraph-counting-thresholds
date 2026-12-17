"""Exact checks of the one-private-variable proof. Python 3.10+, no dependencies."""
from fractions import Fraction as Q
from math import factorial


def log_bounds(x):
    """Rational atanh series with geometric upper tail for x >= 1."""
    assert Q(1) <= x <= Q(8)
    z = (x - 1) / (x + 1)
    n = 60
    lower = sum(2 * z ** (2*i + 1) / (2*i + 1) for i in range(n))
    return lower, lower + 2 * z ** (2*n + 1) / ((2*n + 1) * (1 - z*z))


def exp_bounds(x):
    assert 0 <= x <= 4
    n = 24
    s = sum(x**j / factorial(j) for j in range(n))
    return s, s + x**n / factorial(n) / (1 - x / (n+1))


def main():
    assert log_bounds(Q(2))[0] > Q(6931, 10000)
    assert log_bounds(Q(2))[1] < Q(7, 10)
    assert log_bounds(Q(7))[1] < Q(1946, 1000)
    assert log_bounds(Q(13, 4))[1] < Q(1179, 1000)
    assert log_bounds(Q(20, 3))[1] < Q(19, 10)
    assert log_bounds(Q(8, 7))[0] > Q(1333, 10000)
    assert exp_bounds(Q(1179, 1000))[0] > Q(13, 4)
    assert exp_bounds(Q(1946, 1000))[0] > Q(7)
    assert exp_bounds(Q(19, 10))[0] > Q(20, 3)

    cap = Q(399, 2000)
    shift = cap + Q(1333, 10000) - Q(1, 7)
    a = 2 * shift - Q(4, 13)
    b = 3 * shift + Q(8, 7) - Q(2179, 1000)
    c = shift + Q(4, 7)
    assert a > 0 and 4*a*c - b*b > 0
    print("Quadratic", a, b, c, "negative discriminant", b*b-4*a*c)
    multi = (Q(31, 100) + Q(1, 32)) / Q(7, 4)
    assert multi == Q(195, 1000) < cap
    gap = (2 - 10 * cap) / 9
    rho = Q(99999, 100000)
    assert Q(16, 9) < 2 * rho
    assert all(Q(j*j) / (2*rho)**j < 3 for j in range(1, 4))
    assert 30 * (1-rho) < gap == Q(1, 1800)
    print("Ordinary gap", gap, "budgeted gap at least", gap - 30 * (1-rho))
    left, right = Q(279, 1000), Q(28, 100)
    def step(z):
        return ((1 + z/2) / (1 + z))**11
    assert step(left) > left and step(right) < right
    floor = 11*left/((2+right)*(1+right))
    assert floor > Q(105, 100)
    print("12-regular derivative magnitude exceeds", floor)
    # Uniform messages at the 12-regular fixed point already invalidate
    # a one-step contraction for eleven children in any single smooth coordinate.
    # At the 11-regular fixed point the scalar obstruction disappears.
    z = Q(297, 1000)
    assert ((1 + z/2) / (1 + z))**10 < z
    assert 10*z < (1+z)*(2+z)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
