# Lehmer's totient problem with bounded size or factor count

**Yulin Liu** · Lean 4.36.0 · [Verification log](verification.log)

Let $\omega(n)$ count distinct prime factors. For $n>1$ satisfying $\varphi(n)\mid n-1$, either of the two conditions below guarantees primality.

- [$\omega(n)\le14$](proofs/LehmerCases.lean#L655), with no upper limit on $n$.
- [$n\le10^{26}$](proofs/LehmerCases.lean#L738), with the endpoint included.

Every composite counterexample must have at least 15 distinct prime factors. The lower bound rises to [31](proofs/LehmerCases.lean#L630) if $3\mid n$ or if the integral quotient $(n-1)/\varphi(n)$ is at least 3. The finite searches are checked by Lean kernel evaluation. The argument certifies bounds on the factor patterns, so it need not enumerate every integer through $10^{26}$. The unrestricted Lehmer problem remains outside this proof.

[Two formal applications](proofs/LehmerCases.lean#L760) match the restricted statements [A339907.R1.H1](https://lefttosolve.com/p/oeis-a339907.R1.H1) and [A215486.R1.H2.R1.H2.R1.H1](https://lefttosolve.com/p/oeis-a215486.R1.H2.R1.H2.R1.H1). Neither is a solution of the entire corresponding OEIS question. These files describe the mathematical implications independently of the status of any website submission.

A further [congruence](proofs/Residue.lean) holds without a size or rank cutoff. Every such counterexample would satisfy $n\equiv1\pmod{131072}$. If exactly fifteen odd primes divide it, they cannot all be $3\bmod 4$ because the product is $1\bmod 4$. Thus $2^{16}$ divides the totient. For ranks 15 through 30 the multiplier is two, giving one more factor of two in $n-1$. Higher ranks already give more than enough powers of two.

The classical fifteen-prime-factor lower bound is attributed to [John Renze (2004)](https://library.wolfram.com/infocenter/ID/5483/) in the [2017 literature](https://imar.ro/journals/Mathematical_Reports/Pdfs/2017/1/12.pdf). This is a formal proof of the stated bounds, without a claim that these are the best known bounds.

## 中文要点

假设大于 1 的整数 $n$ 满足欧拉函数值整除 $n-1$。只要不同的素因子不超过 14 个，或者 $n$ 不超过 $10^{26}$，就能断定 $n$ 是素数。若还有合数反例，且它是 3 的倍数或商至少为 3，它必须至少有 31 个不同的素因子。无论其大小如何，每个反例除以 131072 的余数都必须为 1。

The proof combines six local ConjectureLab modules for Lehmer's question and adds two corollaries. Their target types are adapted from the [A339907 reduction by @ytako6706-max](https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/reductions/oeis-a339907.R1.lean) and the [A215486 reduction](https://github.com/lefttosolve2/open-math-agents/blob/319ef748d1544807b27f55914919ca1d48201cf6/reductions/oeis-a215486.R1.H2.R1.H2.R1.lean). Copyright 2026 Guillaume Baud and the Left to Solve contributors. See [LICENSE](LICENSE.open-math-agents) and [NOTICE](NOTICE.open-math-agents). The associated OEIS entries [A339907](https://oeis.org/A339907) and [A215486](https://oeis.org/A215486) belong to the OEIS Foundation under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` instead. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only the project's package paths. Local modules build into a temporary directory. Use `--jobs 1` to reduce peak parallelism.

The [checker](proofs/ReplayLehmer.lean) traversed the dependencies of 11 target declarations, replayed 11,122 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. The replay excludes `sorryAx`, native decision certificates and RH. [SHA256SUMS](SHA256SUMS) records the files in this directory. To verify those hashes use `shasum -a 256 -c SHA256SUMS`.

OpenAI Codex assisted with Lean proof development, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. This archive records formal verification and makes no claim of historical priority or peer review.
