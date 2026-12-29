# Exterior positive mass of a bandlimited function

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

Use the Fourier convention $e^{-2\pi ixt}$. Consider real-valued continuous integrable functions $f$ on $\mathbb R$ with $f(x)=O(|x|^{-b})$ for some $b>1$, $\widehat f(t)=0$ for $|t|\ge1$ and $\widehat f(0)>0$. For $d>0$ write

$$
E_d(f)=\frac{\int_{|x|>d}\max(f(x),0)\,dx}{\widehat f(0)}.
$$

The denominator is the signed integral of $f$. The [sharp infimum](proofs/Beyond.lean#L72) equals $\max(1-2d,0)$. When $0<d<1/2$, [every extremizer](proofs/Unique.lean#L137) is a positive multiple of the Fourier transform of $t\mapsto\sin(2\pi d\max(0,1-|t|))$. At $d=1/2$ the [infimum is unattained](proofs/Critical.lean#L28). For $d>1/2$ the proof constructs [a family of extremizers](proofs/Ray.lean#L20) with equal integral and distinct half-frequency coefficients.

For $\eta>0$, let $C(\eta)$ be the infimum of $\operatorname{Re}\widehat f(1/2)/\widehat f(0)$ subject to $E_{1/2}(f)\le\eta$. The Lean definition averages the real parts at both half-frequencies, equal for real $f$. The [critical cost bounds and limit](proofs/SharpRate.lean#L164) give

$$
\frac{1}{4\pi\eta}\le C(\eta)\le\frac{1}{4\pi\eta}+\frac7\pi\quad(0<\eta\le1/4),\qquad
\lim_{\eta\downarrow0}\eta C(\eta)=\frac1{4\pi}.
$$

## 中文要点

函数可以有正有负。区间外只取正的部分，分母则是整个函数的有符号积分。半径小于 $1/2$ 时，最优函数只差一个正倍数。半径等于 $1/2$ 时下确界是零，但没有函数达到零。继续增大半径就有一族最优函数。临界处若要把区间外的正质量压得很低，归一化的半频系数必然增大，上式精确给出其增长的首项。

The sources are from the local ConjectureLab and Fourier analysis projects. The namespace Brocard records their development history. This result concerns real-variable Fourier analysis.

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/ReplayUpdated.lean) traversed the dependencies of 14 target declarations, replayed 53,584 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
