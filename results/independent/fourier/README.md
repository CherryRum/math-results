# Exterior positive mass of a bandlimited function

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

Let $f$ be a real-valued, continuous, integrable function on $\mathbb R$. Use the Fourier transform

$$
\widehat f(t)=\int_{\mathbb R} f(x)e^{-2\pi ixt}\,dx.
$$

Assume $f(x)=O(|x|^{-b})$ for some $b>1$, $\widehat f(t)=0$ for $|t|\ge1$ and $\widehat f(0)>0$. For $d>0$ write

$$
E_d(f)=\frac{\int_{|x|>d}\max(f(x),0)\,dx}{\widehat f(0)}.
$$

The denominator is the signed integral of $f$. The [sharp infimum](proofs/Beyond.lean#L72) is

$$
\inf_f E_d(f)=\max(1-2d,0).
$$

When $0<d<1/2$, [every extremizer](proofs/Unique.lean#L137) is a positive multiple of the Fourier transform of $t\mapsto\sin(2\pi d\max(0,1-|t|))$. At $d=1/2$ the [infimum is unattained](proofs/Critical.lean#L28). For $d>1/2$ the proof constructs [a family of extremizers](proofs/Ray.lean#L20) with equal integral and distinct half-frequency coefficients.

## The critical radius

For $\eta>0$, let $C(\eta)$ be the infimum of $\operatorname{Re}\widehat f(1/2)/\widehat f(0)$ subject to $E_{1/2}(f)\le\eta$. The Lean definition averages the real parts at $\pm1/2$, which coincide for real $f$. The [critical cost bounds and limit](proofs/SharpRate.lean#L164) give

$$
\frac{1}{4\pi\eta}\le C(\eta)\le\frac{1}{4\pi\eta}+\frac7\pi\quad(0<\eta\le1/4),
$$

$$
\lim_{\eta\downarrow0}\eta C(\eta)=\frac1{4\pi}.
$$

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

The [replay script](proofs/ReplayUpdated.lean) checked 14 targets. It replayed 53,584 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

These files come from the author’s ConjectureLab and Fourier analysis projects, where the work began in the Brocard namespace.

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
