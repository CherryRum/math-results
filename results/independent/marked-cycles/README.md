# A sharp linear recovery threshold for marked parts

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

Start with an integer $n\ge2$. At each step, draw a part uniformly from 1 through the remaining length and subtract it. Stop when no length remains. This gives the [recursive averaging rule](proofs/RunChitaCut.lean#L13). Let $I$ indicate that the list has one part. For each list $S$ of positive integers, let $T_S$ count [ordered selections](proofs/RunChitaMark.lean#L12) of distinct parts with the requested lengths. For example, the list of parts $(2,2,1)$ gives $T_{[2]}=2$ and $T_{[2,2]}=2$.

For any real linear combination $F$ of the statistics $T_S$ whose requested lengths sum to at most $n-2$ per statistic, [the sharp lower bound](proofs/RunChitaResult.lean#L36) is

$$
\mathbb E|I-F|\ge\frac1n.
$$

The zero predictor attains equality. Raising the permitted sum of lengths to $n-1$ gives [exact recovery](proofs/RunChitaLast.lean#L47) for every valid list,

$$
I=1-\frac1n\sum_{j=1}^{n-1}jT_{[j]}.
$$

The proof uses two [parity-weighted averages](proofs/RunChitaResult.lean#L26) that agree on all the lower-order tests and disagree on $I$. The threshold applies to linear combinations of these counts under the recursive splitting law.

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

The [replay script](proofs/RunChitaReplay.lean) checked 50 targets. It replayed 9,748 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The RunChita files come from the author’s local goldbach-local project. Their original Lean namespace is retained.

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
