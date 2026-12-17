# Hypergraph counting thresholds and dominating sets

Python algorithms, exact checks and Lean 4 proofs for **A sharp threshold for one-sided hypergraph penalties and a degree-13 bound for counting dominating sets** by [Anton Standrik](https://orcid.org/0009-0004-3091-4951).

[Preprint](https://www.alphaxiv.org/abs/2612.hypergraph-counting-thresholds) · [Paper DOI 10.83249/xm0y-5r29](https://doi.org/10.83249/xm0y-5r29) · [Software v1.0.0](https://doi.org/10.5281/zenodo.25323715) · [Formal coverage](SCOPE.md) · [MIT license](LICENSE)

## What the algorithms do

- The rational evaluator bounds a partition function on hypergraphs with variable activities at most one. Fully occupied edges incur a specified penalty. The paper determines a sharp threshold for fixed rational penalty caps and bounded occurrence, with unrestricted arities.
- Positive clauses with private variables and graphs with independent representatives of their minimal closed neighborhoods have direct encodings. The unrestricted degree-12 case of counting all dominating sets remains open.
- A separate structural test recognizes the exact conditional counts specified in the paper. It returns a matching and the edge witnesses, or an assignment with one or two omitted terminals and the direction of the discrepancy.

## Run the examples

Use Python 3.10 or later with assertions enabled. The Python programs require only the standard library.

```sh
python3 -IB verify/counter.py verify/private.json --epsilon 1/100
python3 -IB verify/counter.py verify/domination.json --epsilon 1/10000
python3 -IB verify/recognize.py verify/accepted.json
python3 -IB verify/recognize.py verify/rejected.json
python3 -IB verify/check_all.py
```

The first two examples enclose the same count, 45. The recognition examples accept a graph with six clean edge witnesses and find an excess at [0, 1] after one edge is added between auxiliary vertices. The last command ends with `PASS all finite checks`. The [input specification and test inventory](verify/README.md) describe the promise on each problem.

## Verify the proofs

The [Lean replay guide](lean/README.md) explains how to prepare Lean 4.33.1 and its pinned dependencies. If LEAN_BIN and PACKAGES point to the installed binary directory and a matching prebuilt package checkout, run

```sh
python3 -IB lean/replay.py --lean-bin "$LEAN_BIN" --packages "$PACKAGES"
```

The reference run compiled 70 modules in an empty local object directory and verified 376 theorem dependency reports. It rejected 23 changed applications and four corrupted dependency reports. It then replayed the proof modules and the entire import closure in a fresh Lean kernel environment. The complexity-theoretic reductions, the identification of the executable with the mathematical algorithm and some extremal examples remain outside the formal coverage.

## Cite and reproduce

Use version 1.0.0 and its [version DOI](https://doi.org/10.5281/zenodo.25323715) for these results. The ZIP on Zenodo and the release asset on GitHub are the same archive. Run `shasum -a 256 -c SHA256SUMS` from the unpacked directory to verify the files. See [CITATION.cff](CITATION.cff) for citation metadata.

## Research process

Anton Standrik selected the questions with AI assistance and directed the investigation. GPT-6 in Codex developed the algorithms and proofs, searched the literature, wrote the manuscript, figures and code, formalized parts in Lean 4 and ran the checks. Closed AI reviews with GPT-6.3 Astra (max) in OpenResearch contributed counterexamples, tests, comparisons, the exact obstruction for regular degree at least four, the cubic constant 9/128 and equality arguments. The work has not undergone external human peer review.
