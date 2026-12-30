# Possible maxima of Toad sets

Yulin Liu, 30 December 2026. The new files are Obstruction.lean, Forward.lean and Scarcity.lean. The 21 modules listed in core.txt are copied from the local goldbach-local development, tools/legendre-certificates, revision 6f452f76a4809d69158910dfd07ab6bbae001bcd. See [the accompanying license](LICENSE.goldbach-local). The replay driver adapts [Replay.lean.in](https://github.com/CherryRum/math-results/blob/squares-v1.1.0/results/prime-width-dyadic/lean-4.36.0/Replay.lean.in) and RunTulsiReplay.lean to the Toad statements and dependency checks.

The notice below applies to the reused [A111252 module](https://github.com/CherryRum/math-results/tree/squares-v1.1.0/results/prime-width-dyadic). SOURCES.tsv and licenses/ retain the historical references and directory names of that development. Only the Lean 4.36.0 source is used here.

---

# Attribution and modifications

Yulin Liu, *Prime widths between consecutive squares via a dyadic exceptional set*, squares-v1.1.0. OpenAI Codex assisted with exploration, adapting and testing Lean proofs, tool development, and writing. The application and the packaging are contributions to formal verification of a previously accessible infinitude result. No priority claim is made for that result.

The standalone files use parts of 156 modules from the [archived development](https://github.com/CherryRum/math-results/tree/squares-v1.0.0/results/prime-square-intervals). Each was matched byte for byte to that release before selecting declarations. The inputs, in assembly order, are listed in SOURCES.tsv with SHA-256 digests. This list refers to source files before extraction. Comments, unused declarations and imports were removed, scopes and names were adjusted, and proofs and layout were adapted to compile together. PrimeBand gives a self-contained three-band Chebyshev argument. The verification driver adapts ReplayAll.lean from the earlier release.

The analytic development includes work from [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs), [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean) and local work on square intervals. See the [source history and acknowledgements](https://github.com/CherryRum/math-results/blob/squares-v1.0.0/results/prime-square-intervals/NOTICE.md). Copyright (c) 2026 AnalyticNumberTheory-Lean Contributors. All rights reserved. The original licenses and historical source notices are preserved in licenses/. They cover the broader development, including components outside the present proof.

The Lean 4.33.1 compatibility section adapts material from [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) for the older APIs, including conjugation of the completed zeta function and the functional equation for its logarithmic derivative. The argument locating zeros in the left half-plane uses the functional equation and the zeros of the real gamma factor. The Mathlib file list includes sources consulted in deriving replacements. Copyright and author headers are in licenses/AUTHORS.mathlib. The text of Apache 2.0 accompanies the sources.

The predicate is adapted from [@cjchaffin's Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a111252.lean). Copyright 2026 Guillaume Baud and the Left to Solve contributors. The independent file defines this predicate directly. The website-format file imports the statement and uses the type of the named theorem. No upstream theorem body supplies the proof. Original rights and license terms remain with their holders. The package adds no blanket license for other materials.
