# Lean verification for the approximation thresholds

Lean 4.33.1 with the nine revisions in [lake-manifest.json](lake-manifest.json). Mathlib is fixed at 0df444a360eaa60ab8c11dca51a86af692955474. Python 3.10 or later and Git are needed for the replay. No external proof is fetched by replay.py. It copies project sources into an empty temporary directory and places that directory first in an isolated search path.

## Using an existing matching dependency checkout

Run inside this directory. LEAN_BIN is the bin directory of the matching toolchain. PACKAGES contains the pinned dependency directories and their normal Lake builds.

```sh
python3 -IB replay.py --lean-bin "$LEAN_BIN" --packages "$PACKAGES"
```

## Starting with Lean and Lake installed

In an unpacked working copy with network access for the pinned Mathlib dependencies, fetch their prebuilt objects and run the same checker. With a cold cache the download may be substantial.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Sigma \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset \
  Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Complex.ExponentialBounds \
  Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Combinatorics.SimpleGraph.Finite \
  Mathlib.Data.Finset.BooleanAlgebra \
  Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Finset.Sigma \
  Mathlib.Data.Fintype.BigOperators \
  Mathlib.Data.Fintype.Powerset \
  Mathlib.Data.Fintype.Sum \
  Mathlib.Data.Real.Basic \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring
python3 -IB replay.py
```

The separate project build is `lake build Thresholds`. A normal Lake build does not exercise all replay checks. The archived evidence uses the offline route above.

## Expected checks

- Compile all 70 local modules including Audit, with warnings treated as errors. Every import is in the local set or Mathlib.
- Compare 376 named theorem reports to [axioms.json](axioms.json). The only permitted axioms are propext, Classical.choice and Quot.sound. Deliberately omit, duplicate or corrupt report entries to make sure the auditor fails closed.
- [Controls.lean.in](Controls.lean.in) is expected to fail. The checker verifies its exact mutations against the successful reader and demands 23 type mismatches at the designated proof applications. These include removing the edge-cover premise altering the occurrence and graph degrees, dropping pair observations, allowing equality in the strict recovery threshold, and reversing the reported sign of a violating assignment. Rejection of an application is a type check, not a counterexample to every altered statement.
- Replay every local module with leanchecker from its imports. Finally run `leanchecker -v --fresh Audit` to replay the entire imported environment. The optional --skip-fresh flag omits this last test and reports the omission. Neither a cached olean nor a supplied transcript substitutes for a replay.

## Scope

[Audit.lean](Audit.lean) applies the principal statements with their mathematical parameters. The following map describes what has actually been formalized.

| Files | Content |
| --- | --- |
| OneEdge, Factor, Arity, Contraction | A separate half-penalty proof at degree 11 including the explicit arity discount and slack |
| Messages, Segment, Truncation | Derivatives, a mean-value estimate and the final relative error given a legal evaluation tree at half penalty |
| Envelope, Compare, Reduction | Multi-input comparison for the whole shift interval, including nonsymmetric inputs |
| Stationary, Shift, Sharp, Uniform | One-input maximum, shift range, existence and uniqueness of the critical polynomial root, arbitrary-penalty local comparison and uniform absolute row bound |
| Cutoffs, Spin | Rational brackets at degrees 11, 12, 375, 376, a tree two-cycle, and the strict derivative test |
| Conditional | Successive conditional measurements and factor insertions on an arbitrary finite positive probability space |
| Incidence, GraphCounts, GraphClass | All dominating sets, the private-variable sum, the 13/2 degrees, vertex count and degree saving for the independent center partition |
| Host, Ports | Auxiliary cubic-host construction of the earlier proof, quota division and abstract matching involution |
| Transfer | Signed clause scores, rounding arithmetic, twin scores, capacity inequality, gauge, determinant and gap scaling |
| Forced through Size | Recovery of visible rows, matching deficiency, the optimal ratio and the minimum auxiliary count for the labelled model |
| Terminal through AllCounts | Exact unlabelled recovery with only terminal caps, also for irregular targets |
| Upward through Recognition | Strict radius-two threshold for clean witnesses under arbitrary hidden dependencies |
| Misses through RadiusOpt | Conditional loss at two omissions and the graph attaining the bound, including its upper bound for all radii |
| CostsMany through JointThreshold | Weighted selection, the joint lower bound and simultaneous attainment by a single graph |
| LocalTest, Missing, Diagnostic | Signed discrepancies for the structural recognition procedure and the acceptance criterion |

Module ranges follow [replay.py](replay.py). Read [the coverage notes](../SCOPE.md) for the interpretation of each inequality, including the parts of the extremal analysis that remain on paper.

The full approximation algorithm, complexity-theoretic implications, paper-to-code identification and complete Sly–Sun or PCP arguments have not been formally certified. In particular the full implementation does not follow just by invoking relativeError. That theorem assumes the inductively specified Visit relation. A general implication from the previous sufficient criterion to the new result is not asserted. Read the mathematical manuscript for the proof outside Lean.
