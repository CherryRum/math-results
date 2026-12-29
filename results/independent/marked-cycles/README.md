# A sharp linear recovery threshold for marked parts

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

Start at an integer $n\ge2$. Draw a first part uniformly from 1 through the current remainder, subtract the part and continue until the remainder vanishes. This gives the [recursive averaging rule](proofs/RunChitaCut.lean#L13). Let $I$ indicate that the list has one part. For a list $S$ of positive integers let $T_S$ count ordered choices of distinct parts matching its requested lengths.

For any real linear combination $F$ of the statistics $T_S$ whose requested lengths sum to at most $n-2$ per statistic, [the sharp lower bound](proofs/RunChitaResult.lean#L36) is

$$
\mathbb E|I-F|\ge\frac1n.
$$

The zero predictor attains equality. Allowing the length $n-1$ gives [exact recovery](proofs/RunChitaLast.lean#L47) for every valid list,

$$
I=1-\frac1n\sum_{j=1}^{n-1}jT_{[j]}.
$$

The proof uses two [parity-weighted averages](proofs/RunChitaResult.lean#L26) that agree on all the lower-order tests and disagree on $I$. The formal model is the recursive splitting law. The threshold concerns linear combinations of the specified counts.

## 中文要点

从剩余长度中均匀抽取一段，反复操作直到分完。若想利用局部计数的线性组合判断是否只有一段，允许标记的总长度最多为 $n-2$ 时，平均绝对误差至少为 $1/n$。再允许长度为 $n-1$ 的标记，就能逐个样本精确恢复答案。

The RunChita development comes from the local goldbach-local project. The use of a prime-interval project namespace carries no mathematical claim about primes.

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/RunChitaReplay.lean) traversed the dependencies of 50 target declarations, replayed 9,748 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
