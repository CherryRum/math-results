# Mathematical results · 数学成果

Selected research by **Yulin Liu**, independent researcher. Each entry has a dated release with source files, verification instructions and a statement of scope. [中文说明](README.zh-CN.md)

## Results

| Result | What is verified | Downloads |
|---|---|---|
| [P-0117 · Primes in almost all short intervals](results/prime-gap-density) | A finite gap count and a Mathlib-only implication from a second-moment bound. The linked proof uses a third-party RH development | [ZIP](https://github.com/CherryRum/math-results/releases/download/p0117-v1.0.0/P0117-Lean.zip) · [Lean 4.33.1](results/prime-gap-density/lean-4.33.1) · [Lean 4.36.0](results/prime-gap-density/full-4.36.0) · [Website files](results/prime-gap-density/oma) |
| [Prime widths of occupied intervals between consecutive squares](results/prime-square-intervals) | Infinitely many contributing primes in A111252, a corresponding result for A111213, and simultaneous translates in fixed reduced residue classes | [Note](results/prime-square-intervals/paper/Hilliard-EN.pdf) · [Full Lean 4.36.0 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/Hilliard-Lean-4.36.0.zip) |

### A111252 in one Lean file

The [dyadic proof](results/prime-width-dyadic) includes the exceptional-set estimate and finishes with a three-band Chebyshev argument. Each standalone ZIP contains one **unconditional** proof importing only Mathlib, a pinned dependency manifest, a checker and a replay log.

* [Lean 4.33.1 standalone](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.33.1.zip) · [Lean 4.36.0 standalone](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.36.0.zip)
* [OMA format, Lean 4.33.1](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-OMA-4.33.1.zip) · [Local checks and limits](results/prime-width-dyadic/oma)

The earlier [4.33.1 reduction](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/A111252-Reduction-4.33.1.zip) is retained for comparison. It assumes a long-block estimate. The broader 4.36.0 project above remains available for the results about translates and arithmetic progressions.

## Reading and citing a result

For a stable reference use the result title, author, release tag and the [release URL](https://github.com/CherryRum/math-results/releases). Each result records the software versions, its dependencies, the precise statements checked in Lean, and its mathematical background. Kernel checks address formal correctness. Historical priority and peer review are separate questions.

Only selected results are published here. Individual components retain their own licenses and attribution. See the notice in each result directory.
