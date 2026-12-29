# Modified totients and two squarefree linear forms

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

Let $\varphi$ denote Euler's totient. For $n\ge1$ define

$$
\varphi^+(n)=\prod_{\ell^a\parallel n}\bigl(\varphi(\ell^a)+1\bigr),
$$

where each prime $\ell$ appears with its exact exponent in $n$. Fix a nonnegative integer $q$ and consider

$$
\varphi^+(n)+q=2p,\qquad p\ \text{prime},\quad n\ge1.
$$

The [classification](proofs/MandalResults.lean#L201) shows that there are infinitely many pairs $(p,n)$ exactly when $q\not\equiv 2\pmod4$. In the [excluded class](proofs/MandalResults.lean#L191) the sole possibility is $(q,p,n)=(2,2,2)$.

The special cases [question6 and conjecture22](proofs/MandalResults.lean#L101) follow the numbering in [S. Mandal's journal article, p. 906](https://nntdm.net/papers/nntdm-31/NNTDM-31-4-899-907.pdf#page=8). For related work on squarefree prime shifts see [M. E. Changa](https://doi.org/10.1070/RM2003v058n03ABEH000637).

## A uniform lower bound

For every sufficiently large integer $X$ and every integer $0\le q\le X/1000$ in the admissible classes, [Mandal.uniform](proofs/MandalResults.lean#L54) gives at least $0.048 X/\log X$ primes $X/1000<p\le X$ that satisfy $p\equiv1\pmod4$ and make both $p+1$ and $2p-q$ squarefree. Since $\varphi^+(n)=n$ for every squarefree $n$, each such prime yields a solution with $n=2p-q$ and satisfies $\varphi^+(p)<\varphi^+(p+1)$. The theorem does not compute the minimum threshold for $X$.

## Verification

With Git, elan and Python 3.9 or later installed on Linux or macOS, run these commands in this directory.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

To reuse a Lake project with [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), run the following in place of the last two commands.

```sh
python3 verify.py /absolute/path/to/lake/project
```

The script checks the Mathlib revision and compiles the local sources in a temporary directory. Use `--jobs 1` to limit parallel builds.

The [replay script](proofs/ReplayMandal.lean) checked 7 targets. It replayed 75,228 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The four local proof modules are [APBounds](proofs/APBounds.lean), [SquareWeights](proofs/SquareWeights.lean), [PrimeSlices](proofs/PrimeSlices.lean) and [MandalResults](proofs/MandalResults.lean). The Brun–Titchmarsh estimate comes from [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean). The 46 required modules match the files in the [pinned migrated snapshot](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/612ea94b64c1acaa55b4b4597ef4699a65b6a1f6/lean/Migrated/lixiang90/AnalyticNumberTheory-Lean/AnalyticNumberTheory) byte for byte.

Copyright 2026 AnalyticNumberTheory-Lean Contributors. See the [bundled license](proofs/AnalyticNumberTheory/LICENSE). Mathlib supplies the prime number theorem for arithmetic progressions. Some bundled third-party modules emit linter warnings. The four local proof modules use warnings as errors.

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
