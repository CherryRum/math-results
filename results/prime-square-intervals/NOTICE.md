# Source and attribution

Yulin Liu, *Prime widths of occupied intervals between consecutive squares*, version 1.0.0. The author used OpenAI Codex for exploration, literature checks, Lean development, verification tooling, translation and drafting. There is no claim of priority for infinitude or of independent peer review.

## Application and local development

* `src/Hilliard.lean` combines the prime-counting, loss, and application arguments previously developed in three files. It includes a proof of the pointwise equivalence of two predicates. `src/PrimeWidth.lean` gives a new Chebyshev-based reduction for the older Mathlib revision. `src/Bridge.lean` specializes the analytic theorem to the longer block used there.
* The statements correspond to the public contributions of @cjchaffin and @unserus in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents). See [statements.txt](statements.txt) for paths and digests and [the Apache-2.0 text](licenses/LICENSE.open-math-agents). All proof terms for the application are supplied here.
* The other 671 modules were assembled from a local research branch based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs), including local work on square intervals. Local snapshot `05a01d202d313ec4dd89a47b6ce10bbc54e1e3e9` is a provenance identifier. It is not required for installation and is not a public release of the upstream project. Of these modules 670 are byte-identical to their local snapshot sources. In `LocalLegendreTripleArcSlab.lean`, the import of `LocalLegendreTripleArcNumeric` was replaced by five narrower imports. The proof bodies in that file are unchanged. The checker adapts the local RunTulsiReplay approach.
* [SOURCES.tsv](SOURCES.tsv) maps module paths to their origins. The historical READMEs under licenses document the earlier processing of upstream files. Relative paths in them refer to that original development. The archive checksum manifest identifies this version.

## Third-party licenses

The [licenses](licenses) directory preserves Apache-2.0 notices for goldbach-proofs, lixiang90/AnalyticNumberTheory-Lean, subfish-zhou/goldbach-lean and the adapted [SmoothExistence lemma](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/4ecb950126c4290293c5662dfe0e884123171df5/PrimeNumberTheoremAnd/SmoothExistence.lean). The [Guth–Maynard formalization by S. McColm](https://github.com/smccolm/Lean/tree/fded10f393e413f8505b43f41d2e514678446a3c) is used under MIT-0. The two historical source lists give checksums before local modifications. Mathlib and Lean are external prerequisites.

Existing rights, licenses and attribution remain with their respective holders. This release adds no blanket license for the whole collection.
