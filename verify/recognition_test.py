"""Compare the structural algorithm and its signed witnesses with actual counts."""
from collections import Counter
from itertools import combinations
from random import Random
from terminal import brute, oracle, pairs, edges, rows, score
from recognize import recognize


def test(n, H, N, G, complete=False):
    result = recognize(n, H, N, G)
    if complete:
        c = brute(n, N, G).__getitem__
    else:
        c = oracle(n, N, G)
    full = c(0)
    if result["exact"]:
        if n <= 10:
            assert all(c(X) << edges(H, X) == full for X in range(1 << n))
        assert len(result["matching"]) * 2 == n
        assert len(result["witnesses"]) == len(H)
        return "exact"
    missing = result["omitted"]
    assert 1 <= len(missing) <= 2 and len(set(missing)) == len(missing)
    assert all(0 <= x < n for x in missing)
    X = sum(1 << x for x in missing)
    delta = (c(X) << edges(H, X)) - full
    assert delta and result["comparison"] == (">" if delta > 0 else "<"), (G, result, delta)
    return result["reason"]


def small():
    stats = Counter()
    total = 0
    H = pairs(4)
    for N in range(4, 7):
        candidates = pairs(N)
        total += 1 << len(candidates)
        for mask in range(1 << len(candidates)):
            G = [e for i, e in enumerate(candidates) if mask >> i & 1]
            if any(x.bit_count() > 5 for x in rows(N, G)[:4]):
                continue
            stats[test(4, H, N, G, True)] += 1
    assert total == 33856 and "exact" not in stats
    print("all K4 implementations with up to two extra vertices", total,
          "inside cap", sum(stats.values()))
    return stats


def examples(stats):
    H = pairs(4)
    M = [(0, 1), (2, 3)]
    G = M + [(v, i) for i, e in enumerate(H, 4) for v in e]
    for extra in [[], [(10, 11)], [(4, 5)], [(4, 10)], [(4, 10), (5, 10)]]:
        stats[test(4, H, 12, G + extra, True)] += 1
    stats[test(4, H, 10, G[:2] + G[4:], True)] += 1
    for r in range(1, 4):
        for omitted in combinations(range(len(G)), r):
            stats[test(4, H, 10, [e for i, e in enumerate(G) if i not in omitted])] += 1
    # A perfect matching using nonedges of the target is detectable.
    H3 = [(a, b) for a in range(3) for b in range(3, 6)]
    G3 = [(0, 1), (2, 5), (3, 4)] + [(v, i) for i, e in enumerate(H3, 6) for v in e]
    stats[test(6, H3, 15, G3, True)] += 1
    assert test(6, H3, 15, G3) == "terminal edge outside target"

    irregular = sorted(set(H + [(u + 2, v + 2) for u, v in H]))
    G = [(0, 1), (2, 3), (4, 5)] + [(v, i) for i, e in enumerate(irregular, 6) for v in e]
    N = 6 + len(irregular)
    assert test(6, irregular, N, G) == "exact"
    stats["exact"] += 1
    # External components may have high degree. Relabelling must preserve the result.
    rng = Random(9275)
    for turn in range(400):
        H2 = list(irregular)
        G2 = G.copy()
        if turn % 4 == 0:
            G2 += [(N, N+i) for i in range(1, 9)]
        else:
            for _ in range(1 + turn % 6):
                G2.pop(rng.randrange(len(G2)))
            for v in range(6):
                if sum(v in e for e in G2) < sum(v in e for e in irregular)+1:
                    G2.append((v, N+rng.randrange(7)))
            G2 += [(a, b) for a, b in combinations(range(6, N+9), 2) if rng.randrange(10) == 0]
        x, y = list(range(6)), list(range(6, N+9))
        rng.shuffle(x)
        rng.shuffle(y)
        perm = x + y
        hg = [(perm[a], perm[b]) for a, b in H2]
        gg = [(perm[b], perm[a]) for a, b in G2]
        rng.shuffle(hg)
        rng.shuffle(gg)
        status = test(6, hg, N+9, gg)
        assert (status == "exact") == (turn % 4 == 0)
        stats[status] += 1
    reasons = {"exact", "missing terminal neighbor", "new singleton row",
               "retained pair without witness", "pair without witness",
               "terminal edge outside target", "witness has an auxiliary neighbor"}
    assert set(stats) == reasons
    print("diagnostics", sorted(stats.items()))


def bad():
    for args in [(3, pairs(3), 4, []), (4, pairs(4), 5, [(0, 1), (1, 0)]),
                 (4, pairs(4), 4, [(0, 4)]), (4, pairs(4), 6, [(0, i) for i in range(1, 6)]),
                 (4, pairs(4), 4, [(2, 2)]), (4, pairs(4), 4, [(False, 1)]),
                 (4, pairs(4), 3, [])]:
        try:
            recognize(*args)
        except ValueError:
            pass
        else:
            raise AssertionError(args)


def large_minimizer():
    # A larger optimum on K13 with no old edges. Compare the recursor
    # both with the known normalized error and with the smaller optimum.
    n = 13
    H = pairs(n)
    G = [(v, i) for i, e in enumerate(H, n) for v in e]
    N = n + len(H)
    for v in range(n):
        G += [(v, N)] + [(N, N+i) for i in range(1, n)]
        N += n
    assert N - n == 247
    c = oracle(n, N, G)
    full = 2**78 * (2**12 + 1)**13
    assert c(0) == full and c(1) * 16781312 == full * 16781311
    assert 2 * c(3) == full
    assert score(n, N, H, G) * 16781312 == 1
    assert test(n, H, N, G) == "missing terminal neighbor"
    print("K13 nonminimal optimum, auxiliaries", N-n, "D2", "1/16781312")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization")
    counts = small()
    examples(counts)
    bad()
    large_minimizer()
    print("PASS constructive recognition")
