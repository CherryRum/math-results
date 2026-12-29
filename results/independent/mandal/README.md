# Modified totients and two squarefree linear forms

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

For integers $n\ge 1$ define $\varphi^+(n)=\prod_{\ell^a\parallel n}(\varphi(\ell^a)+1)$ over exact prime-power factors. For a nonnegative integer $q$, consider

$$
\varphi^+(n)+q=2p,\qquad p\ \text{prime},\quad n\ge1.
$$

There are infinitely many pairs $(p,n)$ exactly when $q\not\equiv 2\pmod4$. In the excluded class the sole possibility is $(q,p,n)=(2,2,2)$. See [classification and excluded_iff](proofs/MandalResults.lean#L191). The special cases [question6 and conjecture22](proofs/MandalResults.lean#L101) follow the numbering in [S. Mandal's journal article, p. 906](https://nntdm.net/papers/nntdm-31/NNTDM-31-4-899-907.pdf#page=8). For related work on squarefree prime shifts see [M. E. Changa](https://doi.org/10.1070/RM2003v058n03ABEH000637).

The quantitative input is [Mandal.uniform](proofs/MandalResults.lean#L54). For all sufficiently large integers $X$, simultaneously for all $0\le q\le X/1000$ in the admissible classes, at least $0.048 X/\log X$ primes $X/1000<p\le X$ satisfy $p\equiv1\pmod4$ and make both $p+1$ and $2p-q$ squarefree. On squarefree inputs $\varphi^+$ fixes its argument. These primes witness the equation with $n=2p-q$ and satisfy $\varphi^+(p)<\varphi^+(p+1)$. The theorem does not compute the minimum threshold for $X$.

## 中文要点

把每个素数幂上的欧拉函数值加一，再把这些值相乘，就得到修正函数。参数 $q$ 可以取任意非负整数。只要它除以 4 的余数不等于 2，方程就有无穷多组解。余数等于 2 时，所有解只有 $q=p=n=2$ 这一组。上面的计数下界允许 $q$ 随 $X$ 一起增长。

The four local proof modules are [APBounds](proofs/APBounds.lean), [SquareWeights](proofs/SquareWeights.lean), [PrimeSlices](proofs/PrimeSlices.lean) and [MandalResults](proofs/MandalResults.lean). The Brun–Titchmarsh estimate comes from [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean). The 46 required modules match the files in the [pinned migrated snapshot](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/612ea94b64c1acaa55b4b4597ef4699a65b6a1f6/lean/Migrated/lixiang90/AnalyticNumberTheory-Lean/AnalyticNumberTheory) byte for byte. Copyright 2026 AnalyticNumberTheory-Lean Contributors. See the [bundled license](proofs/AnalyticNumberTheory/LICENSE). Mathlib supplies the prime number theorem for arithmetic progressions. Some bundled third-party modules emit linter warnings. The four local proof modules use warnings as errors.

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/ReplayMandal.lean) traversed the dependencies of 7 target declarations, replayed 75,228 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
