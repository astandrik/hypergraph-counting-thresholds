"""Direct graph checks. Count all dominating sets, not just minimal ones."""
from itertools import combinations


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def neighborhoods(n, edges):
    masks = [1 << i for i in range(n)]
    for a, b in edges:
        masks[a] |= 1 << b
        masks[b] |= 1 << a
    return masks


def representatives(masks):
    choices = {m: j for j, m in enumerate(masks)}
    return sum(1 << i for e, i in choices.items()
               if all(f == e or (e & f) != f for f in choices))


def dominate(masks):
    return sum(all(t & x for t in masks) for x in range(1 << len(masks)))


def check_class(n, edges):
    rows = neighborhoods(n, edges)
    private = representatives(rows)
    rest = ((1 << n) - 1) ^ private
    if any(rows[i] & private != 1 << i for i in bits(private)):
        return 0
    groups = [rows[i] & rest for i in bits(private)]
    for v in bits(rest):
        deg = rows[v].bit_count() - 1
        assert sum(t.bit_count() >= 2 and bool(t >> v & 1) for t in groups) <= deg-1
    via = sum(1 << sum(bool(t & x) for t in groups)
              for x in range(1 << n) if not x & private)
    assert via == dominate(rows)
    return 1


def count_lift(n, edges, keep):
    lifted = list(keep)
    for i, (v, u) in enumerate(edges):
        lifted.extend([(v, n+i), (u, n+i)])
    rows = neighborhoods(n+len(edges), lifted)
    spin = sum(1 << sum(bool(x & ((1 << a) | (1 << b))) for a, b in edges)
               for x in range(1 << n))
    return dominate(rows), spin, max(t.bit_count()-1 for t in rows)


def main():
    total = applicable = 0
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            total += 1
            applicable += check_class(n, [pairs[j] for j in bits(mask)])
    assert (total, applicable) == (33867, 20128)
    print("Simple labelled graphs", total, "with independent representatives", applicable)
    tests = 0
    for m in (2, 4, 6):
        keep = {(2*i, 2*i+1) for i in range(m//2)}
        others = sorted(set(combinations(range(m), 2))-keep)
        for k in range(min(4 if m == 6 else 5, len(others)+1)):
            for v in combinations(others, k):
                edges = sorted(set(v) | keep)
                a, b, degree = count_lift(m, edges, keep)
                assert a == b
                assert degree == 1 + max(sum(u in e for e in edges) for u in range(m))
                tests += 1
    assert tests == 316
    print("Matched lifts", tests)
    assert count_lift(2, [(0, 1)], set())[:2] == (5, 7)
    assert count_lift(2, [(0, 1)], {(0,1)})[:2] == (7, 7)
    print("Negative control with one missing retained edge passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
