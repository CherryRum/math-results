# Lehmer's totient problem with bounded size or factor count

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Verification log](verification.log)

Write $\omega(n)$ for the number of distinct prime factors of $n$. For $n>1$ satisfying $\varphi(n)\mid n-1$, either of the two conditions below guarantees primality.

- [$\omega(n)\le14$](proofs/LehmerCases.lean#L655), with no upper limit on $n$.
- [$n\le10^{26}$](proofs/LehmerCases.lean#L738), with the endpoint included.

Every composite counterexample must have at least 15 distinct prime factors. The lower bound rises to [31](proofs/LehmerCases.lean#L630) if $3\mid n$ or if the integral quotient $(n-1)/\varphi(n)$ is at least 3. The Lean kernel checks finite searches over factor patterns. This avoids enumerating every integer through $10^{26}$. The proof leaves the unrestricted Lehmer problem unresolved.

[Two formal applications](proofs/LehmerCases.lean#L764) match the restricted statements [A339907.R1.H1](https://lefttosolve.com/p/oeis-a339907.R1.H1) and [A215486.R1.H2.R1.H2.R1.H1](https://lefttosolve.com/p/oeis-a215486.R1.H2.R1.H2.R1.H1). Both are subproblems of the respective OEIS questions.

## A congruence for every composite counterexample

Without any restriction on size or factor count, [the congruence](proofs/Residue.lean#L56) is

$$
n\equiv1\pmod{131072}.
$$

A counterexample is odd and squarefree. Each factor $p-1$ in the product for $\varphi(n)$ contributes a factor of two. If exactly fifteen primes divide $n$, they cannot all be $3\bmod 4$ because the product is $1\bmod 4$. Thus $2^{16}$ divides the totient. For 15 through 30 distinct prime factors, the quotient $(n-1)/\varphi(n)$ equals two, giving another factor of two in $n-1$. With more factors, the product alone suffices.

A [2017 paper](https://imar.ro/journals/Mathematical_Reports/Pdfs/2017/1/12.pdf) credits [John Renze (2004)](https://library.wolfram.com/infocenter/ID/5483/) with the fifteen-factor lower bound. We make no claim that these bounds are the best known.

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

The [replay script](proofs/ReplayLehmer.lean) checked 11 targets. It replayed 11,122 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The proof combines six local ConjectureLab modules for Lehmer's question and adds two corollaries. Their target types are adapted from the [A339907 reduction by @ytako6706-max](https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/reductions/oeis-a339907.R1.lean) and the [A215486 reduction](https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/reductions/oeis-a215486.R1.H2.R1.H2.R1.lean). Copyright 2026 Guillaume Baud and the Left to Solve contributors. See [LICENSE](LICENSE.open-math-agents) and [NOTICE](NOTICE.open-math-agents). The associated OEIS entries [A339907](https://oeis.org/A339907) and [A215486](https://oeis.org/A215486) belong to the OEIS Foundation under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with Lean proof development, verification and writing.
