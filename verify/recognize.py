"""Recognize the conditional count profile or return a violating omission.

Input is a simple target on integer terminals 0..n-1 and a simple representing
graph on 0..N-1. The minimum target degree is three. Only terminals need a
degree cap in the representing graph. No counting oracle is used.

Time on adjacency lists is O((D+1)*(N+m+M)), for target maximum degree D
and edge counts m, M. Auxiliary vertices need no degree cap. The returned
inequality concerns 2^e(X) c(X) compared with c(empty).
"""
from argparse import ArgumentParser
import json
from pathlib import Path


def adjacency(n, edges):
    if type(n) is not int or n < 1:
        raise ValueError("positive integer vertex count required")
    graph = [[] for _ in range(n)]
    for edge in edges:
        if not isinstance(edge, (tuple, list)) or len(edge) != 2:
            raise ValueError("each edge needs exactly two endpoints")
        u, v = edge
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("bad endpoints or self-loop")
        graph[u].append(v)
        graph[v].append(u)
    last = [-1] * n
    for v, row in enumerate(graph):
        for w in row:
            if last[w] == v:
                raise ValueError("multiple edge")
            last[w] = v
    return graph


def lost_singleton(G, n, degrees, u):
    """Test the maximal full-terminal extension avoiding each possible row."""
    for v in G[u]:
        if v < n or degrees[v] != 1:
            continue
        # The terminal intersection of the closed row of v is exactly {u}.
        selected = [True] * len(G)
        selected[v] = False
        for w in G[v]:
            if w >= n:
                selected[w] = False
        if all(on or any(selected[w] for w in G[x]) for x, on in enumerate(selected)):
            return v
    return None


def reject(X, sign, reason, **extra):
    return dict(exact=False, omitted=X, comparison=sign, reason=reason, **extra)


def recognize(n, target_edges, N, edges):
    H, G = adjacency(n, target_edges), adjacency(N, edges)
    if n > N or min(map(len, H)) < 3:
        raise ValueError("need all terminals and target minimum degree at least three")
    if any(len(G[v]) > len(H[v]) + 1 for v in range(n)):
        raise ValueError("terminal degree above the allowed cap")
    old = [[w for w in G[v] if w < n] for v in range(n)]
    for v in range(n):
        if not old[v]:
            return reject([v], "<", "missing terminal neighbor")

    witness = [[-1] * len(row) for row in H]
    degree = [0] * N
    for a in range(n, N):
        terminals = [v for v in G[a] if v < n]
        degree[a] = len(terminals)
        if len(terminals) != 2:
            continue
        u, v = terminals
        if u > v:
            u, v = v, u
        if v in H[u]:
            i = H[u].index(v)
            witness[u][i] = a

    # Test a missing nonretained edge first. This ensures that if we use
    # the retained case, all other incident nonretained edges have witnesses.
    missing = [None, None]
    labels = []
    for u in range(n):
        for i, v in enumerate(H[u]):
            if u >= v:
                continue
            a = witness[u][i]
            if a < 0:
                missing[int(v in old[u])] = (u, v)
            else:
                labels.append((u, v, a))
    if any(missing):
        u, v = missing[0] or missing[1]
        for x in (u, v):
            z = lost_singleton(G, n, degree, x)
            if z is not None:
                return reject([x], "<", "new singleton row", center=z)
        kind = "retained pair without witness" if missing[0] is None else "pair without witness"
        return reject([u, v], ">", kind)

    # At this point all terminal slots are occupied by one old neighbor
    # and the distinct witnesses for the target edges. Each is unique.
    matching = []
    for u, row in enumerate(old):
        if len(row) != 1:
            raise RuntimeError("inconsistent terminal incidence count")
        v = row[0]
        if v not in H[u]:
            return reject([u, v], "<", "terminal edge outside target")
        if u < v:
            matching.append((u, v))
    for u, v, a in labels:
        if len(G[a]) != 2:
            return reject([u, v], ">", "witness has an auxiliary neighbor", center=a)
    return dict(exact=True, matching=matching, witnesses=labels)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("instance", type=Path)
    args = cli.parse_args()
    print(json.dumps(recognize(**json.loads(args.instance.read_text())), indent=2))
