# Scope of the formal checks

This document distinguishes checked declarations from the surrounding complexity argument. [Lean reader](lean/Audit.lean) · [replay script](lean/replay.py).

## Sources and types

The statements below were compared to the indicated mathematical lemmas after the proofs were written. The manifest fixes those bytes. The reader uses separately stated types and imports the providers together. These checks cannot by themselves certify priority, a complexity class, or that the executable implements the recursion. No theorem asserts the full FPTAS or NP-hardness in Lean.

The most important numerical design choice is that the half penalty is a real number. The comparison in the reader explicitly casts the isolated inequality (1 : ℝ)/2 < 201/400. Natural-number division there would give a false statement. In the root, arity, edge and degree bounds, d and graph sizes are natural numbers. Shifts, probabilities, coefficients, tolerances and the strict gap are real.

## Principal declarations

- **Uniform bound.** In §4, the coefficient controlling a complete edge is measured after subtracting its contribution to outgoing negative log odds. The theorem `sharpThreshold` bounds that excess by bₑc/(b_d d). The definition of `rowSum` in Uniform.lean sums z/(1−z) times the child weights and divides once by c plus the nonnegative field plus the sum of negative log terms. The deficit in `uniformGap` is (c−Bc/p)/(c−d log(1−B)), with p fixed solely by d. It is independent of all child sets and probabilities. The theorem proves its positivity and the upper bound together, without assuming the numerical comparison as a premise.
- **Budgeted error.** `Visit d L u v` represents an abstract finite derivation for the specialized half-penalty recursion with shift 2. The stop constructor at budget zero has a true negative log odds value t in [0,23 log 2], true message log(2+t) and assigned message log 2. The step constructor specifies the current incident set, input sets, nonnegative field, number of positions at most d, and a child derivation at cap 10 for every used input slot. Each child budget is obtained by saturating subtraction of its edge arity. Outputs are the actual two images under the same step. No conclusion about error occurs in these constructors. `recover` multiplies the reciprocal probabilities of zero. The abstract theorem uses the boundary value 1/2. The executable instead propagates two valid endpoints. The argument extending the same contraction to both endpoints is in §5.
- **Finite probability.** `Conditioning.event` requires every listed test to hold. The numerators in `chain` restrict the very same weighted space at each successive test. `add` applies a single edge multiplier, `applyAll` folds these updates, and `ratio` calls the conditionals before each update. The witness ensures the denominators are nonzero. This is a chain rule under positive weights, without a product-distribution assumption.
- **Actual graph.** `liftGraph` uses the disjoint union of old vertices and row vertices. Adjacency between old vertices is exactly K, crosses are exactly membership in R, and no pair of right vertices is adjacent. `Dominates` checks every vertex including the old vertices. `domCount` filters the full finite powerset. `spin` sums over all omitted original sets, charging 1/2 per included row with multiplicity. The formal graph interface allows equal endpoint supports, which strengthens the calculation. The hardness application uses simple host outputs. `independentRows` spells out independence plus containment of closed neighborhoods. Its validity for the constructed graph is part of the conclusion of `hardGraph`. For the positive theorem the passage from minimal representatives to this partition is in §7.
- **Matching.** `Ports.wires` builds an involution for given internal and host involutions and compatible reserved links. `Transfer.bundle` is only the capacity inequality. The identification of the twelve colors by repeated Hall applications, their averaging for general D, and choosing the port bijections are given in §10. The files Host and Ports additionally contain independently useful components of the earlier cubic construction. The manuscript uses a different regularization.
- **Hardness transfer.** `treeCycle` supplies two distinct alternating messages by the intermediate value theorem on [0,1/4]. The rooted update exponent is eleven. `Transfer.gauge` checks the conjugation identity. `Transfer.determinant` and `preference` give the strict phase preference for distinct limiting marginals. None of these is a formal proof of the external Gibbs law, PCP gap or complexity reduction.

## Expanded premise audit

The classifications refer to the individual lemmas above. A data parameter explicitly quantified in the mathematical statement is SOURCE. Finite carrier types and their instances are TYPING. Project-specific hypotheses are expanded into their actual obligations. There is no unrecorded source assumption or author ruling.

### [PrivateCNF.uniformGap](lean/Uniform.lean)

§§3–5, (2), (9), (10).

| Binder | Classification | Interpretation |
|---|---|---|
| ι | TYPING | Index type of positions in an incident edge list. |
| α | TYPING | Type of input indices in each factor. |
| d | SOURCE | Natural number Δ−1, inclusive cap at a non-root. |
| hd | SOURCE | d ≥ 5. Smaller degrees have a separate argument. |
| t | SOURCE | Real root used by the formula. |
| ht.1 | SOURCE | t > 0. |
| ht.2.1 | SOURCE | t < 1. |
| ht.2.2 | SOURCE | t^(d+1)+(d+1)t=d. Existence and uniqueness are proved by rootExists. |
| B | SOURCE | Common real upper bound on penalties. |
| h0 | SOURCE | B ≥ 0. |
| h1 | SOURCE | B is strictly below (1−t)(1+t^(−d)). |
| E | SOURCE | Finite set of incident factor positions. |
| S | SOURCE | For each position, any finite set of its remaining child slots. |
| x | SOURCE | Real array indexed by factor position and slot. |
| b | SOURCE | Real penalty per factor position. |
| a | SOURCE | Negative log of the activity at this vertex. |
| ha | SOURCE | a ≥ 0. Encodes the activity cap. |
| hc | SOURCE | Number of incident factors is ≤ d. |
| hb.1 | SOURCE | For every position in E its penalty is nonnegative. |
| hb.2 | SOURCE | For every position in E its penalty is ≤ B. |
| hx | SOURCE | Every used child probability is positive. |
| hu | SOURCE | Every used child probability is ≤ one half. |

### [PrivateCNF.relativeError](lean/Truncation.lean)

§5, half penalty and the fixed cutoff convention.

| Binder | Classification | Interpretation |
|---|---|---|
| W | SOURCE | Finite set of sequential marginals indexed by naturals. |
| u | SOURCE | Array of real exact messages. |
| v | SOURCE | Array of real cutoff messages. |
| L | SOURCE | Natural budget. |
| ε | SOURCE | Real error tolerance. |
| h | SOURCE | One derivation Visit 11 L per position. Constructors are expanded below. |
| he | SOURCE | ε > 0. |
| hu | SOURCE | ε ≤ 1. |
| hL | SOURCE | 36 times the number of positions times (99999/100000)^L is at most ε. |

### [PrivateCNF.Conditioning.reinsert](lean/Conditional.lean)

§2, successive conditional probabilities.

| Binder | Classification | Interpretation |
|---|---|---|
| Ω | TYPING | Type of residual configurations. |
| s | SOURCE | Finite sample space. |
| w | SOURCE | Weights before incident factors are reinserted. |
| rows | SOURCE | Ordered trials. A trial is a list of tests and a penalty. Equal entries are distinct positions. |
| hw | SOURCE | Every initial weight is positive. Take Ω to be the finite configuration type. |
| h | SOURCE | Every inserted penalty is strictly below 1. |
| x | SOURCE | An all-occupied witness for all trials. |
| hx | SOURCE | The witness belongs to the sample. |
| hrows | SOURCE | Every test in every residual factor is true at this witness. |

### [Domination.hardGraph](lean/GraphClass.lean)

§8, subdivision with a retained matching.

| Binder | Classification | Interpretation |
|---|---|---|
| V | TYPING | Old vertex type. |
| E | TYPING | Indexed edges. |
| Fintype V | TYPING | There are finitely many vertices. |
| Fintype E | TYPING | There are finitely many rows. |
| R | SOURCE | Endpoint sets of the old edges. |
| K | SOURCE | Retained simple graph on the old vertices. |
| two | SOURCE | Each endpoint set has exactly two distinct members. |
| regular | SOURCE | Exactly twelve edge positions contain each old vertex. |
| matchDegree | SOURCE | Exactly one retained neighbor at each old vertex. |
| fromRows | SOURCE | Every retained adjacency is an original edge. This is supplied by the host construction. |

### [Domination.easyGraph](lean/GraphClass.lean)

§7, independent minimal centers.

| Binder | Classification | Interpretation |
|---|---|---|
| V | TYPING | Core type. |
| E | TYPING | Independent center type. |
| Fintype V | TYPING | Finite core. |
| Fintype E | TYPING | Finitely many centers. |
| G | SOURCE | Actual simple graph with vertices partitioned as V plus E. |
| h.1 | SOURCE | No two right-hand vertices are adjacent. |
| h.2 | SOURCE | Every closed neighborhood includes a right-hand closed neighborhood. This follows from minimality. |
| hd | SOURCE | Each degree in the original graph is at most 12. |

### [Domination.Transfer.bundle](lean/Transfer.lean)

§10, aggregate capacity over twin edges.

| Binder | Classification | Interpretation |
|---|---|---|
| D₀ | SOURCE | Bound on the degree before adding twin edges. |
| d | SOURCE | Degree at the old host vertex, unrelated to the tree arity. |
| k | SOURCE | Integer quota parameter. |
| j | SOURCE | Number of exposed unmatched ports on one side. |
| hd | SOURCE | d ≤ D₀. |
| hj | SOURCE | Loss bound 12j ≤ 2(3D₀)k from averaging the twelve colors. |

### [PrivateCNF.treeCycle](lean/Spin.lean)

§8, two distinct positive odds.

The two positive reals are witnesses in the conclusion. There are no input binders.

The expanded audit has 53 SOURCE and 11 TYPING rows, with zero STANDING, RULED and EXCESS rows. This is a semantic review of seven principal interfaces. These seven interfaces are from the analytic and reduction portion. A separate dependency census covers all 376 public theorem declarations. The 23 negative tests check that an altered type no longer receives the same proof. They do not claim each changed statement is independently false.

## Structural results for conditional counting

### Carriers and the two models

All carriers are finite. In the main statements a target is an indexed family `R : E → Finset V`. Every row has two different members, and `Rigidity.linear` says that two different rows intersect in at most one vertex. This excludes parallel edges. In the regular case every original vertex lies in exactly d rows. In the irregular result the lower bound is three rows at every vertex, and the output cap at each original vertex is its own row count plus one. The definitions allow an empty target where the corresponding claims are vacuous.

The graphs are undirected and loopless. `Domination.Dominates` allows a selected vertex to cover itself and includes all nonminimal solutions. In the terminal model the vertex type is V ⊕ A. The auxiliary side is unconstrained in size and structure. `Terminal.fiber G X` filters every auxiliary subset B by domination of the graph by (V ∖ X) ⊔ B. `Terminal.active R X` is the set of rows fully contained in X. Thus `Terminal.correct` compares 2^e(X) times the fiber cardinality to the full-terminal cardinality by equality of natural numbers. `Terminal.fullPos` proves that this scale is positive.

In the labelled model the graph has vertex type (V ⊕ E) ⊕ A. A visible set S names selected vertices, including edge labels. Here `Rigidity.models` requires equivalence of positive multiplicity with hitting every labelled triple. It imposes no a priori incidence pattern. The two optimizations have different meanings and different answers.

### Checked statements and assumptions

| Statement | What goes in | What comes out |
|---|---|---|
| [Terminal.reconstruct](lean/Recover.lean) | Simple target, local minimum degree three, terminal-only caps, exact observations at every set of size at most two | The induced terminal graph has degree one everywhere and uses only input edges. An injective assignment of clean witnesses accounts for every auxiliary contact. |
| [Terminal.allFromTwo](lean/AllCounts.lean) | Same assumptions | Equality for every omitted set, including the empty and full omissions. The auxiliary graph can have unbounded degrees. |
| [Stability.recognized](lean/Recognition.lean) | Regular d ≥ 3, terminal-only caps, 0 ≤ δ < (1−2^(1−d))²/8, observation error at most δ for all sets of size at most two | Distinct clean witnesses for every edge. No matching is assumed. `Upward.twoExtra` allows overlaps and includes both endpoint rows. |
| [Distortion.exactTwo](lean/RadiusOpt.lean) | Regular d ≥ 3, arbitrary nonnegative tolerance | Existence of an implementation at global degree cap d+1 with error at most the tolerance is equivalent to 1−(1−p)^min(2,k) being at most that tolerance. The expression for p is expanded with real division. |
| [Distortion.jointLower](lean/JointThreshold.lean) | Same target, global cap, t ≥ 2, tolerance valid at radius t | Universal lower bound min(J_d,L_t). The clean-structure version `Skeleton.floor` proves the stronger bound L_t. |
| [Distortion.simultaneous](lean/JointThreshold.lean) | Regular simple target of degree d ≥ 3 | One graph with exactly the prescribed size and degree cap. For all t ≥ 2 and all nonnegative tolerances, the accuracy predicate is equivalent to L_t ≤ tolerance. |
| [Rigidity.exactOptimum](lean/Optimum.lean) | Simple regular target, d ≥ 2, arbitrary real ratio bound | Existence of a labelled graph with exact support and the ratio bound is equivalent to (16). Maxima and minima are encoded by inequalities between all pairs of fibers with positive denominator. |
| [Rigidity.optimalSize](lean/Size.lean) and [Rigidity.optimal](lean/Optimum.lean) | Same labelled target. For the lower bound, any implementing graph at the cap with optimal ratio | The least auxiliary size ds+(d+1)j. The lower estimate uses divisibility by the reduced denominator. |
| [Rigidity.necessary](lean/Necessary.lean) | Exact support, equal counts on all hits, terminal caps, shared and linear two-element rows | The retained edges actually form a perfect matching. `Rigidity.otherRow` discharges the extra shared-row premise in the regular regime. |

Here k = |V|−2ν, with ν defined as the maximum cardinality of a set of pairwise disjoint input rows. In Lean this is a finite supremum. Theorems [matchUpper and maxMatch](lean/Optimum.lean) certify the bound and its attainment. The observation predicates use an absolute difference of scaled counts bounded by δ times the positive full count, with no division by a possibly empty fiber. All unlabeled numerical results use real division. The natural divisions and remainders in (16) encode the two block sizes.

### Signed discrepancies in Corollary 9

[Diagnosis.localTest](lean/LocalTest.lean) proves that the singleton test, including existence of a terminal neighbor, is equivalent to equality of the entire extension families. [Diagnosis.singletonLoss](lean/LocalTest.lean) gives strict deficit on failure. [Diagnosis.missingExcess](lean/Missing.lean) uses the two endpoint tests and a priority premise. Either the pair is nonadjacent in the terminal graph or every nonretained input edge has a witness. [Diagnosis.spuriousLoss](lean/Missing.lean) checks the strict count drop when a terminal's only terminal partner is also omitted. For a nonedge the target has no factor of two. [Diagnosis.dirtyExcess and patternIff](lean/Diagnostic.lean) verify a surplus for a witness with an auxiliary neighbor and the exact structural acceptance criterion. Neither the implementation in Python nor the running-time analysis is certified by Lean.

### Independent arguments

The paper averages over trigger events in (15). Lean bounds the simultaneous effect of a shared guard by two specified triggers and its reduced auxiliary capacity. The proof for the canonical upper bound uses an injection adding a missing guard while allowing arbitrary changes to its private leaves. The proof of (16) constructs the graph and uses encodings of its actual fibers. In particular, lower and upper bounds are on the same graph model.

The sharpness family for the strict threshold J_d and the **terminal** minimum-size and classification argument in Appendix A are proved on paper. The corresponding finite examples and counterexamples are in [crossed.py](verify/crossed.py) and [recognition_test.py](verify/recognition_test.py). The minimum size in the separate **labelled** problem of Appendix B does have a Lean proof.

## Verification boundary

The proof sources were checked against pinned external dependency objects, with a second replay of the complete Audit import closure from a fresh environment. Its source hashes, output status and theorem names are checked independently. This uses the same Lean kernel twice with different initial environments. The same proof assistant and its trusted runtime are used throughout.

The comparison to the earlier scalar criterion for unbounded edge sizes, Hermite–Lindemann, the bit-operation complexity of the full evaluator, Sly–Sun's phase theorem, Håstad's gap and Dinur's expanders remain external to the mechanized part. In particular, no theorem removes the independent-representatives assumption for the upper bound on domination.
