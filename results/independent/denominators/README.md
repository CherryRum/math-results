# Growth of the reduced denominators of two totient quotients

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

Let $d_-(n)$ and $d_+(n)$ be the reduced denominators of $(n^2-1)/\varphi(n)^2$ and $(n^2+1)/\varphi(n)^2$, respectively. Both [tend to infinity](proofs/Denominators.lean#L102) as $n\to\infty$. This is a limit statement, with no monotonicity assumption.

For $n>1$ and $M\ge1$, the proof first bounds $n$ in terms of $M$ alone when $\varphi(n)^2\mid M(n^2\pm1)$. Take $M$ to be the reduced denominator. The [explicit inequalities](proofs/Denominators.lean#L190) are

$$
n\le 2^{2^{8R(d_-(n))}},\qquad n\le 2^{65d_+(n)^2},\qquad R(M)=273(273\cdot210^4 M^4)^3.
$$

The [two Pell corollaries](proofs/Denominators.lean#L130) give bounds uniform in $D$ when $n^2-Dy^2=\pm1$ and $\varphi(n)\mid my$ for a fixed positive multiplier $m$. The resulting bounds are very large.

## 中文要点

把两个分数分别约到最简，分母都会趋于无穷。换句话说，先固定一个分母上限，只有有限多个 $n$ 能满足。固定正乘数 $m$ 时，这也给两种符号的佩尔方程中额外满足整除条件的第一坐标一个与 $D$ 无关的上界。

The proof combines the local [Pell congruence lemmas](proofs/ConjectureLab/LehmerTotient/) with [rank estimates](proofs/Rank.lean) and [product bounds](proofs/Products.lean).

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/Replay.lean) traversed the dependencies of 7 target declarations, replayed 25,411 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
