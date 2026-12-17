"""Boundary and counterexamples for the radius-two recognition result."""
from fractions import Fraction as F
from itertools import product, combinations
from terminal import brute, rows, oracle, score, pairs, edges, error


def threshold(d):
    return (1 - F(2, 2**d))**2 / 8


def crossed(d):
    n = d + 1
    H = pairs(n)
    special = [(0, 1), (2, 3)]
    # Each doubled edge gets two witnesses. Joining the two pairs of
    # witnesses creates four degree-three vertices. There are no old edges.
    G = [(v, n + j) for j in range(4) for v in special[j // 2]]
    G.extend([(n, n + 2), (n + 1, n + 3)])
    ordinary = [e for e in H if e not in special]
    G.extend((v, i) for i, e in enumerate(ordinary, n + 4) for v in e)
    N = n + len(H) + 2
    masks = rows(N, G)
    assert max(x.bit_count() for x in masks) == d + 2
    for u, v in special:
        assert all(masks[a] != (1 << a) | (1 << u) | (1 << v) for a in range(n, N))
    c = oracle(n, N, G)
    base = c(0)
    assert base == 1 << (N - n)
    for u in range(n):
        assert 1 - F(c(1 << u), base) == F(1, 2 ** (d + int(u < 4)))
    for e in H:
        u, v = e
        gap = F(2 * c((1 << u) | (1 << v)), base) - 1
        assert gap == (threshold(d) if e in special else 0)
    if d in (3, 4):
        assert brute(n, N, G) == [c(x) for x in range(1 << n)]
    print("sharp degree", d, "full", base, "special pair", c(3), "D2", threshold(d))


def singleton_regression():
    H = pairs(4)
    G = [(0, 4), (1, 4), (0, 5), (1, 5), (4, 11), (5, 12), (2, 3)]
    G.extend((v, i) for i, e in enumerate(H[1:], 6) for v in e)
    counts = brute(4, 13, G)
    assert counts[:4] == [288, 280, 280, 274]
    assert F(counts[0] - counts[1], counts[0]) == F(1, 36)
    assert score(4, 13, H, G) == F(65, 72)
    print("two nonclean witnesses allow singleton losses", counts[:4])


def overlap(d):
    # Rows 0 and 1 are the paired witnesses. The next two groups
    # contain the other incident witnesses. Two further bits allow
    # independent, repeated or cross-linked designated neighbors.
    m = 2 * d + 2
    u = 3 | ((1 << (d - 1)) - 1) << 2
    v = 3 | ((1 << (d - 1)) - 1) << (d + 1)
    samples = [s for s in range(1 << m) if s & u and s & v]
    bad = 1
    tested = 0
    for z, w in product(range(1, m), range(m)):
        if w == 1:
            continue
        tested += 1
        zz, ww = (1 << z) | 1, (1 << w) | 2
        survival = F(sum(bool(s & zz and s & ww) for s in samples), 1 << m)
        bad = min(bad, survival)
    assert bad == (1 + threshold(d)) / 2
    print("fair-bit cases", d, tested, "lowest pair survival", bad)


def verify_arithmetic():
    for d in range(3, 81):
        delta = threshold(d)
        q = F(1, 2**d)
        alpha = 1 - 2*q
        target = (1 + delta) / 2
        smaller = [(1 - 2 * delta) * alpha, alpha**2,
                   (1 - delta) * alpha * (1 - q),
                   (1 - 2 * delta) * (1 - q)**2,
                   (1 - 2 * delta) * F(3, 4),
                   (1 - delta) * (F(1, 2) + alpha**2/4)]
        assert min(smaller) > target
        assert F(1, 2) + alpha**2/16 == target
        assert error(q, 2) < q and error(q, 2) < delta
    print("strict comparisons d=3 through 80")


def adjacency_test(n, H, N, G):
    r = rows(N, G)
    h = rows(n, H)
    terminals = (1 << n) - 1
    assert all(r[v].bit_count() <= h[v].bit_count()+1 for v in range(n))
    assert min(x.bit_count() for x in h) >= 4
    for v in range(n):
        old = r[v] & terminals
        if old.bit_count() != 2 or old & ~h[v]:
            return False
    wanted = {x for x in (1 << u | 1 << v for u, v in H)}
    for a in range(n, N):
        if not r[a] & terminals:
            continue
        x = r[a] ^ 1 << a
        if x not in wanted:
            return False
        wanted.remove(x)
    return not wanted


def irregular():
    # A cubic complete graph with a second, overlapping clique on
    # the other four vertices. Its middle edge has endpoints of degree 5.
    H = sorted(set(pairs(4) + [(u+2, v+2) for u, v in pairs(4)]))
    G = [(0, 1), (2, 3), (4, 5)] + [(v, i) for i, e in enumerate(H, 6) for v in e]
    N = 6 + len(H)
    assert adjacency_test(6, H, N, G)
    c = oracle(6, N, G)
    assert all(c(X) << edges(H, X) == c(0) for X in range(64))
    # A disjoint auxiliary component can exceed every terminal cap.
    extras = [(N, N+i) for i in range(1, 10)]
    assert adjacency_test(6, H, N+10, G+extras)
    assert score(6, N+10, H, G+extras) == 0
    checks = 0
    for k in [1, 2]:
        for gone in combinations(range(len(G)), k):
            candidate = [e for j, e in enumerate(G) if j not in gone]
            assert not adjacency_test(6, H, N, candidate)
            assert score(6, N, H, candidate) > 0
            checks += 1
    for i, j in pairs(len(H)):
        candidate = G + [(6+i, 6+j)]
        assert not adjacency_test(6, H, N, candidate)
        assert score(6, N, H, candidate) > 0
        checks += 1
    print("irregular recovery and rejected edits", checks)


def main():
    singleton_regression()
    verify_arithmetic()
    irregular()
    for d in (3, 4, 5):
        overlap(d)
    for d in (3, 4, 5, 6, 7, 8, 12, 17):
        crossed(d)
    print("PASS sharp recognition checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization")
    main()
