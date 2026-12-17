"""Deterministic enclosures for one-sided soft hypergraph interactions.

All arithmetic on counts, cutoffs and intervals is rational. The recursion tracks
occurrences, so identical factors are distinct. See README for proved regimes.
"""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction as Q
from decimal import Decimal
import re
import json
from math import prod
from pathlib import Path

Edge = tuple[int, Q]
Interval = tuple[Q, Q]


def positive(field):
    if isinstance(field, (float, bool)):
        raise ValueError("use rational strings or integers")
    if isinstance(field, str):
        token = field.strip()
        if re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", token):
            a, _, b = token.partition("/")
            return Q(int(Decimal(a)), int(Decimal(b or "1")))
        if re.fullmatch(r"[+-]?(?:[0-9]+[.][0-9]*|[.][0-9]+)",token):
            return Q(Decimal(token))
        raise ValueError("Use an integer, finite decimal, or numerator/denominator")
    return Q(field)


def fraction_text(value):
    """Exact base-ten, even when Python limits str(int). No global limit changes."""
    num = str(Decimal(value.numerator))
    if value.denominator == 1:
        return num
    return num + "/" + str(Decimal(value.denominator))


def coordinates(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


@dataclass(frozen=True)
class System:
    activity: tuple[Q, ...]
    edges: tuple[Edge, ...]
    scale: Q = Q(1)
    label: str = "spin"

    def __post_init__(self):
        if self.scale <= 0 or any(not 0 < w <= 1 for w in self.activity):
            raise ValueError("positive scale and activities in (0,1] required")
        for mask, b in self.edges:
            if not (0 <= mask < (1 << len(self.activity))) or not (0 <= b < 1):
                raise ValueError("invalid edge mask or penalty")

    def cap(self):
        return max(Counter(v for s, _ in self.edges for v in coordinates(s)).values(),
                   default=0)

    def ceiling(self):
        return max((b for s, b in self.edges if s), default=Q(0))


def mask_of(variables, n):
    out = 0
    for v in variables:
        if type(v) is not int or not 0 <= v < n:
            raise ValueError("vertices must be in 0, ..., n-1")
        out |= 1 << v
    return out


def prepare(n, rows, activity=None, scale=Q(1), label="spin"):
    """Normalize constants and singletons once, retaining every larger factor."""
    if type(n) is not int or n < 0:
        raise ValueError("invalid vertex count")
    weights = [Q(1)] * n if activity is None else [positive(a) for a in activity]
    if len(weights) != n or any(not 0 < a <= 1 for a in weights):
        raise ValueError("bad activity vector")
    rest = []
    for support, raw in rows:
        b = positive(raw)
        if not 0 <= b < 1:
            raise ValueError("penalty must be in [0,1)")
        h = mask_of(support, n)
        if not h:
            scale *= 1-b
        elif not h & (h-1):
            weights[h.bit_length()-1] *= 1-b
        elif b:
            rest.append((h, b))
    return System(tuple(weights), tuple(rest), Q(scale), label)


def private_cnf(n, clauses, private=1):
    """Return a system counting satisfying assignments, including unused variables."""
    if type(private) is not int or private < 1:
        raise ValueError("positive number of private variables required")
    if type(n) is not int or n < 0:
        raise ValueError("invalid declared variables")
    scopes = [mask_of(c,n) for c in clauses]
    freq = Counter(v for h in scopes for v in coordinates(h))
    deleted = 0
    for h in scopes:
        options = [v for v in coordinates(h) if freq[v] == 1]
        if len(options) < private:
            raise ValueError("too few private variables in a clause")
        deleted |= sum(options[:private])
    idx = {b:i for i,b in enumerate(coordinates(((1<<n)-1)^deleted))}
    rows = [([idx[v] for v in coordinates(h & ~deleted)],Q(1, 2**private))
            for h in scopes]
    return prepare(len(idx), rows, scale=Q(2**(private*len(scopes))), label="cnf")


def dominating(n, edges):
    """Reject graphs which do not have independent minimal-row representatives."""
    if type(n) is not int or n < 0:
        raise ValueError("invalid vertex count")
    closed = [1<<v for v in range(n)]
    for v,w in edges:
        if type(v) is not int or type(w) is not int or v == w or min(v,w)<0 or max(v,w)>=n:
            raise ValueError("bad undirected edge")
        closed[v] |= 1<<w
        closed[w] |= 1<<v
    core = {}
    for i,row in enumerate(closed):
        core.setdefault(row,i)
    independent = [i for row,i in core.items()
                   if not any(t != row and t & row == t for t in core)]
    I = sum(1<<i for i in independent)
    if any(closed[i] & I != 1<<i for i in independent):
        raise ValueError("minimal closed neighborhoods lack independent representatives")
    idx = {b:i for i,b in enumerate(coordinates(((1<<n)-1)^I))}
    rows = [([idx[v] for v in coordinates(closed[i] & ~I)],Q(1,2)) for i in independent]
    return prepare(len(idx),rows,scale=Q(2**len(independent)),label="domination")


def pin_one(edges, v):
    """Pin a variable occupied. Empty factors cancel in further marginal ratios."""
    return tuple((h & ~v,b) for h,b in edges if h & ~v)


def pin_zero(edges, v):
    return tuple((h,b) for h,b in edges if not h & v)


@dataclass
class Evaluation:
    instance: System
    nodes: int = 0
    leaves: int = 0
    max_child_degree: int = 0
    cache: dict = field(default_factory=dict)

    def marginal(self, v, edges, budget, root=False):
        # Explicit stack, so a long chain never requires a deep interpreter stack.
        first = (v, edges, budget)
        if first in self.cache:
            return self.cache[first]
        pending = [(first, self._expand(v, edges, budget, root))]
        reply = None
        while pending:
            task, frame = pending[-1]
            try:
                child = frame.send(reply)
                reply = self.cache.get(child)
                if reply is None:
                    pending.append((child, self._expand(*child, False)))
            except StopIteration as finished:
                reply = finished.value
                self.cache[task] = reply
                pending.pop()
        return self.cache[first]

    def _expand(self, v, edges, budget, root):
        self.nodes += 1
        incident = [(h^v,b) for h,b in edges if h & v]
        if not root:
            self.max_child_degree = max(self.max_child_degree,len(incident))
        lo = hi = self.instance.activity[v.bit_length()-1]
        if budget <= 0:
            self.leaves += 1
            lo *= prod(1-b for _,b in incident)
        else:
            prior = pin_zero(edges,v)
            for h,b in incident:
                before = prior
                plo = phi = Q(1)
                # A conditional chain inside THIS factor. Restore prior below.
                k = h.bit_count()
                for w in coordinates(h):
                    pl,pu = yield (w,before,budget-k)
                    plo *= pl
                    phi *= pu
                    before = pin_one(before,w)
                lo *= 1-b*phi
                hi *= 1-b*plo
                if h:
                    prior += ((h,b),)
        return lo/(1+lo),hi/(1+hi)

    def interval(self, budget):
        self.cache.clear()
        a = b = self.instance.scale
        active = self.instance.edges
        for v in coordinates((1<<len(self.instance.activity))-1):
            lo,hi = self.marginal(v,active,budget,True)
            a /= 1-lo
            b /= 1-hi
            active = pin_zero(active,v)
        return a,b


def approximate(instance,epsilon):
    epsilon = positive(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("require 0 < epsilon <= 1")
    s = Evaluation(instance)
    n = len(instance.activity)
    budget, limit = 1, n*n+1
    while True:
        lo, hi = s.interval(budget)
        if hi <= (1+epsilon)*lo:
            return lo,hi,budget,s
        if budget >= limit:
            raise AssertionError("uncertainty after exact recursion")
        budget = min(limit,budget*2)


def parse(data):
    n = data["n"]
    if data["kind"] == "cnf":
        return private_cnf(n,data["clauses"],data.get("private",1))
    if data["kind"] == "domination":
        return dominating(n,data["edges"])
    if data["kind"] == "spin":
        return prepare(n, data["rows"], data.get("activity"))
    raise ValueError("unsupported kind")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("data",type=Path)
    cli.add_argument("--epsilon",default="1/100")
    args=cli.parse_args()
    instance=parse(json.loads(args.data.read_text()))
    a,b,L,s=approximate(instance,args.epsilon)
    print(json.dumps(dict(kind=instance.label,lower=fraction_text(a),upper=fraction_text(b),exact=(a==b),
                     epsilon=fraction_text(positive(args.epsilon)),budget=L,visited=s.nodes,
                     truncated_calls=s.leaves,nontrivial_degree=instance.cap(),
                     largest_penalty=fraction_text(instance.ceiling())),indent=2))


if __name__=="__main__":
    main()
