# A111252 · Mathlib-only reduction

**Yulin Liu** · [Full result and source](https://github.com/CherryRum/math-results/tree/squares-v1.0.0/results/prime-square-intervals)

This Lean 4.33.1 file proves a finite alternative, a lower bound for the number of prime widths using Chebyshev's estimates, and the infinitude of A111252 **assuming** an explicit bound on empty square intervals. It has no imports outside Mathlib. It does not establish the analytic bound on its own.

For large N, let E(N) count the integers k in the half-open interval [N, N + N²) for which the open interval (k², (k+1)²) contains no prime. The single hypothesis, named `PrimeWidth.Sparse`, is

$$
E(N) \leq 4N^2 / N^{27/200000}
$$

for all sufficiently large N. The proof assigns every odd prime q in (2N, N²] to k = (q−1)/2. If no contributing prime exceeds N, all of these indices must be vacant. Chebyshev's lower bound gives more labels than the bound allows.

In the full Lean 4.36.0 project, `Bridge.lean` proves the bound using the bundled analytic development. It then applies this exact file and proves the original target without hypotheses.

## Reproduce

Use the following commands from this directory on macOS or Linux with Git and elan installed. Dependencies are fixed in the toolchain and Lake files. The Mathlib cache is downloaded only for the listed imports and their dependencies.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.NumberTheory.Chebyshev Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring
sh check.sh
```

The script reads `PrimeWidth.lean` beside it in the ZIP or from `../src` in the complete repository. It compiles the file in a temporary directory and prints the precise theorem and axiom lists. The three axiom lists should contain only propext, Classical.choice and Quot.sound. Verification is local. No acceptance by Left to Solve is claimed.

## Attribution

The predicate follows [@cjchaffin's statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a111252.lean) for [OEIS A111252](https://oeis.org/A111252). The original project's Apache 2.0 license and notice accompany the ZIP. OpenAI Codex assisted in development, testing and drafting. This release asserts no priority for infinitude and adds no blanket license for the collection.
