# Mathematical results · 数学成果

Selected research by **Yulin Liu**, independent researcher. Each entry has a dated release with source files, verification instructions and a statement of scope. [中文说明](README.zh-CN.md)

## Lean studies · [Download the 11 archives](https://github.com/CherryRum/math-results/releases/tag/studies-v1.0.0)

The [eight stand-alone studies](results/independent) include proof sources, dependency pins, scripts and empty-kernel replay logs. None uses the Riemann hypothesis. The first three give exact classifications or sharp extrema.

| Study | Scope |
|---|---|
| [Bandlimited functions](results/independent/fourier) | Exterior positive mass has sharp infimum $\max(1-2d,0)$, unattained only at $d=1/2$. The critical cost has leading constant $1/(4\pi)$. |
| [Mandal's modified totient](results/independent/mandal) | For $q\ge0$, infinitely many solutions to $\varphi^+(n)+q=2p$ with prime $p$ exist exactly for $q\not\equiv2\pmod4$. |
| [Pell multipliers](results/independent/pell) | For $x^2-2y^2=1$ with $\varphi(x)\mid my$, uniqueness of the nontrivial natural solution is equivalent to $4\nmid m$ and $6\nmid m$. |
| [Totient denominators](results/independent/denominators) | Both reduced denominators of $(n^2\pm1)/\varphi(n)^2$ tend to infinity. |
| [One vanishing moment](results/independent/one-moment) | Exact values and attainment for three constrained integral problems and their duals. |
| [Marked parts](results/independent/marked-cycles) | In a recursive splitting model, one additional unit in the marking budget changes the optimal linear recovery error from $1/n$ to zero. |
| [Lehmer restrictions](results/independent/lehmer) | A composite counterexample must exceed $10^{26}$, have at least 15 distinct prime factors and equal 1 modulo 131072. |
| [Grimm matchings](results/independent/grimm) | A sufficient criterion via fractional weights. Its applicability to all composite runs is open. |

### Three companion archives

- [Square intervals](results/square-row-applications) · For almost every prime $2N<p\le4N$ in a fixed reduced residue class, both blocks of square intervals starting at $\lfloor p/2\rfloor$ and $p$ contain a prime in each row through offset $\lfloor N^{1/5}\rfloor$. This extends the A111252 project without RH. It implies an infinitely-often version of Brocard's conjecture.
- [Prime-gap applications](results/prime-gap-applications) · Erdős 233 (fourth-log bound), Erdős 462 and the 0.525 exponent. The archive separates conditional implications from the applications linked to a third-party RH development.
- [Left to Solve](results/left-to-solve-steps) · Seven local checker records using Lean 4.33.1. [PR #403124](https://github.com/lefttosolve2/open-math-agents/pull/403124) submits one subproblem proof and two reductions.

## Earlier releases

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
