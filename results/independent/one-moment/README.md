# Three exact formulas for one vanishing moment

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

On a compact interval $I$, consider real integrable functions $g$ with $|g|\le1$ on $I$ and $\int_I gk=0$. For each kernel below the proof computes both extrema, with attained equality

$$
\max_g \int_I g(x)\,dx=\min_{c\in\mathbb R}\int_I |1-ck(x)|\,dx.
$$

- [Cosine on $[0,1]$](proofs/Windows.lean#L124). For $k(x)=\cos(Ax)$ and $0<A\le\pi$, the value is $1-2\arcsin(\sin(A)/2)/A$.
- [Hyperbolic cosine on $[0,1]$](proofs/Windows.lean#L156). For $k(x)=\cosh(Ax)$ and $A>0$, the value is $2\operatorname{arsinh}(\sinh(A)/2)/A-1$.
- [Exponential on $[-1,1]$](proofs/Windows.lean#L180). For $k(x)=e^{Ax}$ and $A>0$, the value is $2\log(\cosh A)/A$.

The constraint gives $\int_I g=\int_I g(1-ck)\le\int_I |1-ck|$. The proof chooses a point that balances the kernel integral across the two subintervals and uses a sign change at that point to attain equality.

## 中文要点

把函数限制在 $-1$ 到 $1$ 之间，再要求它与指定核相乘后积分为零，最多还能保留多少积分？这里给出余弦、双曲余弦和指数三个核的精确答案，并同时给出达到最值的选择。

The two source modules under [Conjectures/Goldbach](proofs/Conjectures/Goldbach/) come from the local goldbach-local development. [Windows.lean](proofs/Windows.lean) formalizes both attained extrema. The claim is limited to the stated integral problems.

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/ReplayWindows.lean) traversed the dependencies of 3 target declarations, replayed 41,689 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
