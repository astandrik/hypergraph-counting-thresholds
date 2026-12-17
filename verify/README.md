# Finite checks and the reference evaluator

All commands below are run from this directory with Python 3.10 or later. The Python standard library suffices. The algorithms use rational arithmetic. The reference evaluator is a proof companion, with no claim of practicality for worst-case near-critical instances.

```sh
python3 -IB check_all.py
python3 -IB counter.py private.json --epsilon 1/100
python3 -IB counter.py domination.json --epsilon 1/10000
python3 -IB recognize.py accepted.json
python3 -IB recognize.py rejected.json
```

The private-CNF example gives the interval [45, 317/7] for an exact answer of 45. The domination example gives [45,45]. Both represent the triangle incidence example in the paper.

## Input and output

Use an explicit finite set of n labelled variables or vertices, numbered from 0 through n−1. Include unused variables in n. Size is measured with n explicit labels, including all isolated ones. Running time is not claimed to be polynomial in the length of the binary numeral n alone. Weights and tolerances accept integers, finite decimal strings or rational strings such as "1/64". Use strings for long integers and all nonintegral values. The evaluator does not alter the interpreter's integer conversion limits.

- **cnf** takes `n`, `clauses` (a list of lists of variable indices) and optional `private` (default 1). All literals are positive. Within one clause a repeated variable is one literal. Indexed clause positions are distinct. Each must have at least the specified number of variables occurring in no other clause.
- **domination** takes `n` and `edges` (unordered pairs of distinct labels). It checks independence of the representatives of minimal closed neighborhoods. A graph outside this class is rejected. Edge repetitions are collapsed to a simple graph.
- **spin** takes `n`, `rows` (a list of [support, penalty] pairs) and an optional `activity` list of length n. A row contributes 1−penalty when every label in its support is occupied. Repeated supports are kept. Example input

```json
{"kind":"spin","n":3,"activity":[1,1,"1/2"],"rows":[[[0,1,2],"1/2"],[[0,1],"1/64"]]}
```

The answer lies in [lower,upper]. Both endpoints are exact rational strings. Either endpoint is a valid approximation once upper ≤ (1+epsilon) lower. The program doubles the budget until this holds, with a finite exact fallback. Its validity extends to inputs outside the easy regime but polynomial running time only follows under the stated promise. The counter reports the degree and largest penalty of nontrivial residual factors after singleton and empty factors have been removed. It does not predict complexity from those two printed numbers.

## What is checked

| Program | Check |
|---|---|
| local_bound.py | Special half-penalty rational certificate and direct 12-regular tree test |
| general_check.py | Uniform shift bounds, both endpoints of the arity estimate, six threshold pairs and two witnesses outside the older scalar criterion |
| witnesses.py | Attainable hypertree, graph potential, activity counterexample and rational lower bounds for the older comparison |
| domination.py | Independent representatives, degree saving, count and exact scaling, plus the missing-edge control |
| wiring.py | Copying incidences, twin quotas, matching assembly, sign of the determinant and exact two-cycle barriers |
| stress.py | Signed NAE triangles and a concrete double-cover instance with five matching reservations exceeding the capacity of one group |
| regression.py | Large rational I/O with a tightened digit limit, all-positive clause convention and degree-12 examples |
| crosscheck.py | Brute-force partition sums and every root marginal on the indicated small families, interval checks, repeated scopes and a separate enumeration of dominating sets |
| extension.py | Closed-row tests, labelled fibers with arbitrary auxiliary adjacencies on a triangle, larger examples and optimal grouping |
| terminal.py | Conditional counts by a separate exact recurrence, brute-force comparisons, perturbed graphs and equality examples |
| crossed.py | The singleton error, shared witness neighbors, crossed constructions through selected degrees up to 17 and irregular targets |
| recognition_test.py | Exhaustive signed tests on small graphs, perturbations of irregular realizations and the 247-auxiliary minimizer on 13 terminals |

The 71 inputs in wiring.py have at least one edge. The large wiring test in stress.py uses an illustrative D = 15, k = 2. Neither is meant to be a sample from a phase-separated distribution. The quantities 32,906, 13,400 and 33,867 refer to lists of input systems and graphs. These counts do not measure independent stochastic trials.

## Conditional recognition without a counting oracle

The two recognition examples use the same target, a complete graph on four terminals. The first represents it exactly. The second contains one extra edge between auxiliary witnesses. The diagnostic returns an omission set of size one or two and the direction in which the conditional count disagrees. For the second input the returned pair is [0,1] with sign >.

The four JSON fields are `n` for the number of terminals, `target_edges` for the edges on 0 through n−1, `N` for the total number of vertices in the implementation, and `edges` for its edges on 0 through N−1. Both graphs must be simple. The target must be nonempty with minimum degree at least three. A terminal may have at most one more edge than in the target. Other vertices have no cap. Inputs outside this promise raise an error. A negative answer inside the promise is a mathematical discrepancy.

In the response, `comparison` compares the exact integers 2^e(X) c(X) and c(empty) in this order. On success, `matching` lists the retained target edges and the triples in `witnesses` give both endpoints followed by the auxiliary vertex. Labels are arbitrary outside the terminals. No call to the counting scripts is made by recognize.py.

The runtime in Corollary 9 counts operations on adjacency lists with integer vertex identifiers. For fixed target degree it is linear in the total graph sizes. The tests use exact counting only for cross-validation. In particular, the 30,114 eligible small graphs on the K4 target all fail exact recognition, because they have fewer than six possible witnesses. Positive controls with sufficient auxiliaries and disjoint auxiliary components are separate.
