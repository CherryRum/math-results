# Growth of the reduced denominators of two totient quotients

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

Let $d_-(n)$ and $d_+(n)$ be the reduced denominators of $(n^2-1)/\varphi(n)^2$ and $(n^2+1)/\varphi(n)^2$, respectively. Both [tend to infinity](proofs/Denominators.lean#L114) as $n\to\infty$. For any fixed bound, only finitely many integers $n$ can have either denominator below it.

For $n>1$ and $M\ge1$, the proof first bounds $n$ in terms of $M$ alone when $\varphi(n)^2\mid M(n^2\pm1)$. Take $M$ to be the reduced denominator. The [explicit inequalities](proofs/Denominators.lean#L190) are given in terms of $R(M)=273(273\cdot210^4 M^4)^3$.

$$
n\le 2^{2^{8R(d_-(n))}},\qquad n\le 2^{65d_+(n)^2}.
$$

The [two Pell corollaries](proofs/Denominators.lean#L130) give bounds uniform in $D$ when $n^2-Dy^2=\pm1$ and $\varphi(n)\mid my$ for a fixed positive multiplier $m$. Squaring the divisibility condition lets us use $M=m^2$ in either case. The resulting bounds on $n$ are very large.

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

The [replay script](proofs/Replay.lean) checked 7 targets. It replayed 25,411 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The proof combines the local [Pell congruence lemmas](proofs/ConjectureLab/LehmerTotient/) with [rank estimates](proofs/Rank.lean) and [product bounds](proofs/Products.lean).

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
