# A multiplier criterion for the Pell equation

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

Fix a nonnegative integer $m$ and consider integer solutions $x>1$, $y\ge0$ of

$$
x^2-2y^2=1,\qquad \varphi(x)\mid my.
$$

The pair $(3,2)$ is a solution for every $m$ because $\varphi(3)=2$. The [classification](proofs/Pell.lean#L167) shows that it is the unique solution if and only if

$$
4\nmid m\qquad\text{and}\qquad 6\nmid m.
$$

When $4\mid m$, $(17,12)$ is another solution. When $6\mid m$, $(99,70)$ is another. These [two witnesses](proofs/Pell.lean#L158) suffice to disprove uniqueness in the exceptional cases. Additional solutions may exist.

The [uniqueness proof](proofs/Pell.lean#L118) uses the [half-index decomposition](proofs/ConjectureLab/LehmerTotient/PellHalf.lean) and [multiplicative order constraints](proofs/ConjectureLab/LehmerTotient/PellOrder.lean). The dependency check excludes a previously proved special case for one multiplier.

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

The [replay script](proofs/ReplayPell.lean) checked 8 targets. It replayed 11,546 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The mathematical files come from the local ConjectureLab totient project and its Pell extension.

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
