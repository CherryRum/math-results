# Prime widths of occupied intervals between consecutive squares

**Yulin Liu** · Independent researcher · [Two-page note](paper/Hilliard-EN.pdf) · [Version 1.0.0](https://github.com/CherryRum/math-results/releases/tag/squares-v1.0.0)

For a prime $p$, write $k=\lfloor\sqrt p\rfloor$. Is $2k+1$ also prime for infinitely many such $p$? The answer is **yes**. The full project proves infinitude, infinitude of distinct prime widths, and a density result for prescribed translates. It allows empty intervals and leaves Legendre's conjecture open.

For example, $29$ and $31$ both lie between $25$ and $36$. Those are two contributing primes but only one width, $11$. This distinction matters for [A111252](https://oeis.org/A111252) and [A111213](https://oeis.org/A111213). We check both formal statements for contributing primes and separately count distinct widths.

## Two downloads

| Archive | Scope |
|---|---|
| [Hilliard-Lean-4.36.0.zip](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/Hilliard-Lean-4.36.0.zip) | Complete unconditional proofs with the local analytic development. Requires the pinned external Mathlib installation. |
| [A111252-Reduction-4.33.1.zip](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/A111252-Reduction-4.33.1.zip) | One Lean source file, Mathlib imports only. Infinitude is conditional on `PrimeWidth.Sparse`. [Check instructions](portable/README.md). |

The single-file source in the second ZIP is byte-for-byte the [file used in the complete proof](src/PrimeWidth.lean). These are local checks. Neither ZIP is a submission in the [Left to Solve single-file format](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md#proofs).

## The stronger statement

Write $I_k=(k^2,(k+1)^2)$. Fix positive coprime integers $a,m$. For each $N$ choose a set $D_N$ of integers in $[0,N]$ with $|D_N|\leq 2 N^{1/10000}$ for all sufficiently large $N$. Count primes $q$ satisfying

$$
 2N < q \leq 4N, \qquad q \equiv a \pmod m,
 \qquad I_{(q-1)/2+d}\cap\mathbb P \ne \varnothing
 \quad\text{for every } d \in D_N.
$$

The count is asymptotic to $2N/(\varphi(m)\log N)$. The set of shifts is chosen before $q$. In particular the shifts can include every integer from $0$ to $\lfloor N^{1/10000}\rfloor$.

The proof combines the prime number theorem in arithmetic progressions with a bound on empty intervals. Each fixed shift excludes at most $8N^{1-27/200000}$ labels. The union of all exclusions is at most $16N^{1-7/200000}=o(N/\log N)$.

## Lean proofs

| Where | Verified content |
|---|---|
| [Hilliard.lean](src/Hilliard.lean) | `SquareLabels.many`, `SquareLabels.runs`, `SquareLabels.widths`, and the formal targets for A111252 and A111213. `HilliardCheck.samePrime` proves pointwise equivalence. `OMA.solution` derives A111252 via A111213. |
| [PrimeWidth.lean](src/PrimeWidth.lean) | A different final counting step. Chebyshev's lower bound counts prime widths up to $N^2$. Discard widths at most $2N$, then charge each failed width to a different empty interval. |
| [Bridge.lean](src/Bridge.lean) | `PrimeWidth.sparse_from_longer` proves the missing analytic estimate by setting $K=N^2$ in [RunAllStarts.longer](src/RunAllStarts.lean). `PrimeWidth.via_chebyshev` proves the exact A111252 target without using either original main proof or the prime number theorem in progressions. |

The counting proofs share the same deep analytic input. The two-page note also gives a shorter argument using Bazzanella's published estimate. That classical argument and its larger admissible range of shifts are on paper only.

## Reproduce the complete check

Use Git, elan and Python 3.10 or later on macOS or Linux. From the directory containing this README, verify the manifest with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. Then run

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get
python3 verify.py --jobs 2
```

This downloads a substantial Mathlib cache and compiles all 674 source modules in a temporary directory. For a smaller memory footprint use `--jobs 1`. With a pre-existing Lake project at the required Mathlib commit, skip the downloads and run

```sh
python3 verify.py /absolute/path/to/that/project --jobs 2
```

[verify.py](verify.py) checks the Mathlib commit, compiles the source graph and runs [ReplayAll.lean](ReplayAll.lean). The three application modules treat warnings as errors. Some upstream modules emit warnings. For an independent build omit `--reuse`, which trusts existing objects.

The recorded run reused 572 previously built modules whose sources and import dependencies were matched locally. The remaining 102 modules were compiled in two stages. [The verification log](verification.log) records the checks. The final replay starts with an empty kernel, checks the proof dependencies for seven targets, and compares all 90,610 replayed declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. The checker rejects `sorryAx` and dependencies on the Riemann hypothesis. This applies to the checked targets and their dependencies.

## Prior work and attribution

* The unconditional exceptional-set estimate in [Bazzanella (2000)](https://doi.org/10.1007/s000130050469), recalled on [p. 159 of his 2004 paper](https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/07.pdf#page=1), already suffices for infinitude.
* A [public AI-authored note dated 17 November 2026](https://github.com/globalskymail-ctrl/oeis-proofs/blob/cfaefe77cc3bb55a51733e2ecf9ea90518cb811b/A111252.pdf) states the same infinitude result explicitly via [Stadlmann's mean-square gap estimate](https://arxiv.org/abs/2212.10867). The author of this repository makes no priority claim for infinitude.
* The formal route draws on [Guth and Maynard](https://arxiv.org/abs/2405.20552), [S. McColm's Lean development](https://github.com/smccolm/Lean/tree/fded10f393e413f8505b43f41d2e514678446a3c), and local square-interval work in a branch derived from [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See [NOTICE.md](NOTICE.md) and [SOURCES.tsv](SOURCES.tsv) for details.
* The website predicates are recorded in [statements.txt](statements.txt). OpenAI Codex assisted with formalization, testing, literature searches and drafting. Independent peer review is not claimed.
