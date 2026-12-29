# A multiplier criterion for the Pell equation

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

Take $m\ge0$ an integer. Among natural numbers $x>1$ and $y\ge0$, consider

$$
x^2-2y^2=1,\qquad \varphi(x)\mid my.
$$

The unique solution is $(3,2)$ exactly when $4\nmid m$ and $6\nmid m$. The [classification](proofs/Pell.lean#L155) covers all multipliers. When $4\mid m$, $(17,12)$ is another solution. When $6\mid m$, $(99,70)$ is another. These two witnesses do not enumerate every solution in the exceptional cases.

The [uniqueness proof](proofs/Pell.lean#L118) uses the [half-index decomposition](proofs/ConjectureLab/LehmerTotient/PellHalf.lean) and [multiplicative order constraints](proofs/ConjectureLab/LehmerTotient/PellOrder.lean). The checker also excludes a prior result specific to one multiplier.

## 中文要点

在佩尔方程中加上 $\varphi(x)\mid my$，就能精确判断什么时候只剩 $(3,2)$ 这一组解。只要 $m$ 既不是 4 的倍数，也不是 6 的倍数，唯一性就成立。若任一整除条件成立，上面的具体例子说明唯一性失效。

The mathematical files come from the local ConjectureLab totient project and its Pell extension.

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/ReplayPell.lean) traversed the dependencies of 8 target declarations, replayed 11,546 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
