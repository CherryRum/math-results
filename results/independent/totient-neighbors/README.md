# Euler’s totient at a prime and its successor

**Yulin Liu** · [中文](README.zh-CN.md) · [Lean proof](proofs/TotientNeighbor.lean) · [Verification log](verification.log)

The only prime at which Euler’s totient increases on passing to the next integer is 2. For every prime $p$,

$$
\varphi(p+1)-\varphi(p)
\begin{cases}
>0 & p=2,\\
=0 & p=3,\\
<0 & p>3.
\end{cases}
$$

## Proof

The first three values are $\varphi(2)=1$, $\varphi(3)=2$ and $\varphi(4)=2$. For an odd prime $p$, the integer $p+1$ is even. Only the odd residues modulo $p+1$ can be coprime to it. Hence, for $p>3$,

$$
\varphi(p+1)\le \frac{p+1}{2}<p-1=\varphi(p).
$$

## A distinction on page 906

Immediately before Theorem 2.12, [Mandal (2025), p. 906](https://nntdm.net/papers/nntdm-31/NNTDM-31-4-899-907.pdf#page=8) suggests that the strict increase occurs at infinitely many primes for the ordinary totient. Taken literally, this sentence is contradicted by the calculation above.

Theorem 2.12 and Open Question 6 on the same page concern the modified totient $\varphi^+$. The two comparisons already differ at $p=5$. The ordinary values at 5 and 6 are 4 and 2, while the modified values are 5 and 6. The [separate proof of Open Question 6](https://github.com/CherryRum/math-results/blob/studies-v1.0.0/results/independent/mandal/proofs/MandalResults.lean#L101) treats that function.

Sagar Mandal, [“Divisibility and sequence properties of σ⁺ and φ⁺”](https://doi.org/10.7546/nntdm.2025.31.4.899-907), *Notes on Number Theory and Discrete Mathematics* **31** (2025), no. 4, 899–907.

## Lean verification

The proof compares the two natural numbers directly because natural subtraction in Lean truncates negative differences to zero. The declarations `rise_iff`, `equality_iff` and `decrease` give the three cases. The set of primes giving a strict increase is computed in `only_two`.

With Git, elan and Python 3.9 or later, run the following commands in this directory.

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project` with [the pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [checker](proofs/ReplayTotientNeighbor.lean) replayed all 8,629 declarations reachable from eight targets in an empty Lean 4.36.0 kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

The replay code adapts the local `RunTulsiReplay` checker based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [license](LICENSE.goldbach-local). OpenAI Codex assisted with formalization, verification and editing.
