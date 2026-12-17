"""Terminal checks for the subdivision stability theorem.

Counts use exact recursive elimination on the actual closed neighborhoods.
There is no presupposed clean row, support constraint or product distribution.
Only stdlib is used. The small brute force uses a separate implementation.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from random import Random


def bits(s):
    while s:
        a = s & -s
        yield a.bit_length() - 1
        s ^= a


def pairs(n):
    return list(combinations(range(n), 2))


def edges(H, X):
    return sum((X >> v) & (X >> w) & 1 for v, w in H)


def rows(N, G):
    r = [1 << i for i in range(N)]
    for u, v in G:
        assert u != v and 0 <= u < N and 0 <= v < N
        assert not (r[u] >> v & 1)
        r[u] |= 1 << v
        r[v] |= 1 << u
    return r


def brute(n, N, G):
    r = rows(N, G)
    all_v = (1 << n) - 1
    counts = [0] * (1 << n)
    for D in range(1 << N):
        if all(D & x for x in r):
            counts[(~D) & all_v] += 1
    return counts


def oracle(n, N, G):
    r = rows(N, G)

    def normalize(k, masks):
        unique = sorted(set(masks), key=lambda m: (m.bit_count(), m))
        result = []
        for x in unique:
            if not x:
                return 0
            if not any(x & y == y for y in result):
                result.append(x)
        return rec(k, tuple(result))

    @lru_cache(None)
    def rec(k, masks):
        if not masks:
            return 1 << k
        x = masks[0]
        bit = x & -x
        when_set = rec(k - 1, tuple(y for y in masks if not bit & y))
        if bit == x:
            return when_set
        return when_set + normalize(k - 1, (y & ~bit for y in masks))

    def count(X):
        selected = ((1 << n) - 1) ^ X
        return normalize(N - n, (x >> n for x in r if not selected & x))
    return count


def error(q, k):
    return 1 - (1 - q * q / (1 + q)) ** k


def canonical(n, H, match, M, d):
    assert all(x.bit_count() == d + 1 for x in rows(n, H))
    used = [v for uv in match for v in uv]
    assert len(used) == len(set(used)) and set(match) <= set(H)
    uncovered = set(range(n)).difference(used)
    assert not any({u, v} <= uncovered for u, v in H)
    G = list(match)
    for i, (u, v) in enumerate(H, n):
        G.extend([(u, i), (v, i)])
    a = n + len(H)
    for v in sorted(uncovered):
        G.append((v, a))
        G.extend((a, a + i) for i in range(1, d + 1))
        a += d + 1
    assert max(x.bit_count() for x in rows(a, G)) == d + 2
    c = oracle(n, a, G)
    full = c(0)
    assert full == 2 ** len(H) * (2 ** d + 1) ** len(uncovered)
    q = F(1, 2 ** d)
    worst = F(0)
    nb = rows(n, H)
    checked = 0
    for s in range(M + 1):
        for omitted in combinations(range(n), s):
            X = sum(1 << v for v in omitted)
            isolated = sum(v in uncovered and X & nb[v] == (1 << v) for v in omitted)
            g = F(c(X) << edges(H, X), full)
            assert 1 - g == error(q, isolated)
            worst = max(worst, 1 - g)
            checked += 1
        assert worst == error(q, min(s, len(uncovered)))
    print("attainment", d, n, len(uncovered), "X tested", checked, "max error", worst)
    return a, G


def direct_comparisons():
    rng = Random(4096541)
    for n in range(1, 6):
        for extras in range(6):
            N = n + extras
            for _ in range(8):
                G = [uv for uv in pairs(N) if rng.randrange(4) == 0]
                c = oracle(n, N, G)
                assert [c(i) for i in range(1 << n)] == brute(n, N, G)
    print("exact recursion agrees with direct subset counts on 240 graphs")
    assert brute(3, 4, [(0, 1), (1, 2), (2, 3), (0, 3)]) == [2, 2, 2, 1, 2, 1, 1, 0]
    assert sum(brute(3, 6, [(0, 1)] + [(u + 2, v + 2) for u, v in pairs(4)])) == 45
    assert sum(1 << (3 - edges(pairs(3), X)) for X in range(8)) == 45
    print("C3 and C4 agree through two omissions only, aggregate example 45")


def score(n, N, H, G):
    c = oracle(n, N, G)
    count = c(0)
    return max(abs(F(c(X) << edges(H, X), count) - 1)
               for X in range(1 << n) if X.bit_count() <= 2)


def attacks():
    H = pairs(4)
    G = [(0, 1), (2, 3)] + [(v, i) for i, e in enumerate(H, 4) for v in e]
    assert score(4, 10, H, G) == 0
    assert score(4, 12, H, G + [(10, 11)]) == 0
    tried = 0
    for e in pairs(10):
        if e in G:
            continue
        GG = G + [e]
        if any(x.bit_count() > 5 for x in rows(10, GG)[:4]):
            continue
        assert score(4, 10, H, GG) >= F(1, 32)
        tried += 1
    for e in G:
        drop = [f for f in G if f != e]
        D = score(4, 10, H, drop)
        assert D >= (F(1, 32) if e[1] >= 4 else F(1, 8))
        tried += 1
    print("attacks on K4, changed edges", tried)

    # The cap on the hidden degree is genuinely needed for the positive margin.
    n = 5
    H = pairs(n)
    N, G = canonical(n, H, [(0, 1), (2, 3)], 5, 4)
    assert score(n, N + 1, H, G + [(15, N)]) < error(F(1, 16), 1)
    # Keep all proper clean rows, but put arbitrary dependencies among the auxiliary vertices.
    rng = Random(1101375)
    checked = 0
    for _ in range(200):
        G2 = [(v, i) for i, e in enumerate(H, 5) for v in e]
        M = rng.randrange(3)
        G2.extend([(2 * j, 2 * j + 1) for j in range(M)])
        a = rng.randint(1, 7)
        for v in range(2 * M, n):
            if rng.randrange(5):
                G2.append((v, 15 + rng.randrange(a)))
        for u, v in pairs(a):
            if rng.randrange(3) == 0:
                G2.append((15 + u, 15 + v))
        if max(x.bit_count() for x in rows(15 + a, G2)) > 6:
            continue
        D = score(n, 15 + a, H, G2)
        assert D >= error(F(1, 16), 1)
        checked += 1
    assert checked >= 150
    print("arbitrary hidden graphs and nonmaximum matchings", checked)


def arithmetic():
    for d in range(3, 51):
        q = F(1, 2 ** d)
        b = 1 + 2 ** d
        assert 2 * b >= 5 * d + 2
        assert error(q, 2) < F(1, 32)
        for r in range(1, d + 2):
            loss = (1 - (1 - q) ** r) / (1 + 2 ** (d + 1 - r))
            assert loss >= error(q, r)
            assert (loss == error(q, r)) == (r == 1)
    # Worst case constants for zero, one and two dirty pair witnesses.
    eps = F(1, 32)
    assert F(3, 8) + 2 * eps < (1 - eps) / 2
    assert F(9, 16) > (1 + eps) / 2
    assert F(1, 2) + F(9, 64) - 2 * eps > (1 + eps) / 2
    assert F(1, 2) + F(9, 256) > (1 + eps) / 2
    assert error(F(1, 4096), 1) == F(1, 16781312)
    print("rational checks for d = 3 through 50")


def main():
    direct_comparisons()
    arithmetic()
    attacks()
    canonical(4, pairs(4), [(0, 1), (2, 3)], 4, 3)
    canonical(13, pairs(13), [(i, i + 1) for i in range(0, 12, 2)], 2, 12)
    H = pairs(5) + [(u + 5, v + 5) for u, v in pairs(5)]
    N, G = canonical(10, H, [(0, 1), (2, 3), (5, 6), (7, 8)], 10, 4)
    # Replace the two separate guards by a terminal pair outside H.
    assert score(10, 30, H, G[:44] + [(4, 9)]) == 1 - F(15, 16) ** 2
    # Removing vertex 0 leaves three odd components, giving matching deficiency two.
    H = []
    M = []
    for a in (1, 6, 11):
        H.extend((a + u, a + v) for u, v in pairs(4) if (u, v) != (0, 1))
        H.extend([(a, a + 4), (a + 1, a + 4), (0, a + 4)])
        M.extend([(a, a + 2), (a + 1, a + 3)])
    canonical(16, H, M + [(0, 5)], 3, 3)
    print("PASS terminal tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization")
    main()
