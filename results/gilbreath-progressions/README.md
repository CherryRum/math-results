# The first two Gilbreath differences of primes in arithmetic progressions

**Yulin Liu** · 30 December 2026 · [中文](README.zh-CN.md) · [Lean proof](proofs/Progression.lean#L106) · [Verification log](verification.log)

## A counterexample to additional conjecture (1) in A358691

For a positive odd integer $k$, list the primes of the form $kj+2$, $j\ge 0$, in increasing order. Call this row $S_k$. Replace each row by the absolute differences of adjacent entries and let $G_i(k)$ be the first entry after $i$ such operations. The entry $2$ belongs to the starting row since $j=0$ is allowed.

[Additional conjecture (1) in the comments to OEIS A358691](https://github.com/oeis/oeisdata/blob/0511d9a82701173fc7b4e49d4b9794132b657209/seq/A358/A358691.seq#L14-L16) asserts that $G_i(k)=k$ for all $i\ge 1$.

* For $k=7$ the first two primes are $2,23$. The intervening candidates $9,16$ are composite. Thus $G_1(7)=21$.
* For $k=11$ the first three primes are $2,13,79$. The next row starts with $11,66$, so $G_1(11)=11$ and $G_2(11)=55$.

The second example survives the extra requirement that $k+2$ be prime. These counterexamples concern only the first additional conjecture. The main sequence of [A358691](https://oeis.org/A358691), the classical Gilbreath conjecture and the question of eventual constancy are separate problems.

## Prescribing the first difference

**Theorem.** A nonnegative integer $r$ is odd if and only if for every pair of nonnegative integers $D,B$ there exists an odd $k>B$ such that

$$
G_1(k)=rk,\qquad G_2(k)>Dk.
$$

In particular, the first difference can equal $k$ while the ratio $G_2(k)/k$ is arbitrarily large.

**Proof.** Necessity follows because $2+rk$ must be an odd prime. For sufficiency, fix an odd $r$ and put $M=D+2r$. We will arrange that among the indices $1\le j\le M$, only $j=r$ gives a prime.

By Dirichlet's theorem choose a prime $p_0=ur+2>2M+2$. Set

$$
Q=\prod_{\substack{1\le j\le M\\j\ne r}}(uj+2).
$$

We have $\gcd(p_0,rQ)=1$. Indeed $p_0>r$, and if it divided a factor $uj+2$, it would divide $r(uj+2)-j(ur+2)=2(r-j)$, a nonzero integer of absolute value less than $p_0$.

Apply Dirichlet's theorem again to obtain a prime $p=p_0+vrQ>p_0+Br$. Set $k=u+vQ$. Then $k>B$, and $kr+2=p$ implies that $k$ is odd. For every other index $1\le j\le M$, the integer $uj+2$ is a proper divisor of $kj+2$.

The first three primes in the progression are therefore $2,2+rk,2+sk$ for some $s>M$. It follows that $G_1(k)=rk$ and $G_2(k)=(s-2r)k>Dk$. $\square$

## Formal verification

[Isolated.lean](proofs/Isolated.lean#L31) constructs the isolated prime. [Progression.lean](proofs/Progression.lean) enumerates all primes in the progression using Nat.nth and proves [the characterization](proofs/Progression.lean#L106), [the two counterexamples](proofs/Progression.lean#L127) and [the negation of the stated claim](proofs/Progression.lean#L153). The difference recursion comes from [AbsoluteDifferences.lean](proofs/AbsoluteDifferences.lean) in the author's conjecture-lab. The proof uses [Dirichlet's theorem from Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L463).

Lean 4.36.0 compiled the three modules. [Replay.lean](proofs/Replay.lean) replayed and compared 67,764 declarations reachable from 11 targets in an empty kernel. The only axioms were propext, Classical.choice and Quot.sound.

Using Git, elan and Python 3.9 or later, run these commands in this directory.

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
~~~

With an existing Lake project at the same Mathlib revision, replace the last two commands with the following.

~~~sh
python3 verify.py /absolute/path/to/project
~~~

The checker adapts RunChitaReplay and RunTulsiReplay from the local development based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See [the license](LICENSE.goldbach-local). OpenAI Codex assisted with the derivation, formalization, testing and writing. No claim of priority is made.
