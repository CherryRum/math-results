# Three exact formulas for one vanishing moment

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

On a compact interval $I$, consider real integrable functions $g$ with $|g|\le1$ on $I$ and $\int_I gk=0$. For each of the following kernels, the maximum and minimum are attained and agree.

$$
\max_g \int_I g(x)\,dx=\min_{c\in\mathbb R}\int_I |1-ck(x)|\,dx.
$$

- [Cosine](proofs/Windows.lean#L124) on $[0,1]$. For $k(x)=\cos(Ax)$ and $0<A\le\pi$, the value is $1-2\arcsin(\sin(A)/2)/A$.
- [Hyperbolic cosine](proofs/Windows.lean#L156) on $[0,1]$. For $k(x)=\cosh(Ax)$ and $A>0$, the value is $2\operatorname{arsinh}(\sinh(A)/2)/A-1$.
- [Exponential](proofs/Windows.lean#L180) on $[-1,1]$. For $k(x)=e^{Ax}$ and $A>0$, the value is $2\log(\cosh A)/A$.

The constraint gives $\int_I g=\int_I g(1-ck)\le\int_I |1-ck|$. The [proof](proofs/Windows.lean#L14) chooses $b$ so that the integrals of $k$ on either side of $b$ agree. Set $c=1/k(b)$ and choose $g$ to take opposite values $1$ and $-1$ on the two sides, with the sign of $1-ck$. This attains equality.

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

The [replay script](proofs/ReplayWindows.lean) checked 3 targets. It replayed 41,689 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The two source modules under [Conjectures/Goldbach](proofs/Conjectures/Goldbach/) come from the local goldbach-local development. [Windows.lean](proofs/Windows.lean) formalizes both attained extrema. The claim is limited to the stated integral problems.

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
