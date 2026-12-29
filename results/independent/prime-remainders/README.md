# Parity of remainders from three consecutive primes

**Yulin Liu** · [中文](README.zh-CN.md) · [Lean proof](proofs/Parity.lean) · [Verification log](verification.log)

Let $p_0=2,p_1=3,\ldots$ be the primes in increasing order. Take the product of two consecutive primes and divide it by the next prime. Write $r_i$ for the least nonnegative remainder,

$$
r_i=(p_i p_{i+1})\bmod p_{i+2}.
$$

Among the first $N$ terms, let $O_N$ count odd remainders and $E_N$ count even ones. The [ratio theorem](proofs/Parity.lean#L226) answers the limiting question in [Shalom's 2018 post](https://math.stackexchange.com/questions/2711319/why-this-behaviour-of-primes).

$$
\lim_{N\to\infty}\frac{O_N}{E_N}=0.
$$

The ratio can increase. The first five remainders are $1,1,2,12,7$, so the ratio [rises from $1$ to $3/2$](proofs/Parity.lean#L241) at the fifth term. The first two prefixes have no even term. We use the ordinary ratio for $N\ge3$.

## A bound for every prefix

Set $x=p_i$, $y=p_{i+1}$ and $z=p_{i+2}$. As Robert Israel observed in [OEIS A182126](https://oeis.org/A182126), the congruence $xy\equiv(z-x)(z-y)\pmod z$ gives an [exact criterion](proofs/Parity.lean#L103).

$$
r_i=(z-x)(z-y)\quad\Longleftrightarrow\quad(z-x)(z-y)<z.
$$

Both factors exceed one, and $z-y$ is even since $y$ and $z$ are odd. Their product is therefore even and composite. Let $F_N$ count indices $0\le i<N$ at which the equality fails. Every [odd remainder](proofs/Parity.lean#L127) and every [prime remainder](proofs/Parity.lean#L135) occurs among those exceptions.

At each exception, $z\le(z-x)(z-y)\le(z-x)^2$. Hence [the square roots differ by at least one half](proofs/Parity.lean#L154).

$$
\sqrt z-\sqrt x=\frac{z-x}{\sqrt z+\sqrt x}\ge\frac12.
$$

Summing over all indices gives [the bound](proofs/Parity.lean#L169)

$$
\begin{aligned}
F_N&\le 2\sum_{i=0}^{N-1}\bigl(\sqrt{p_{i+2}}-\sqrt{p_i}\bigr)\\
   &=2\bigl(\sqrt{p_{N+1}}+\sqrt{p_N}-\sqrt{3}-\sqrt{2}\bigr)\\
   &\le 4\sqrt{p_{N+1}}.
\end{aligned}
$$

The [prime number theorem in Mathlib](proofs/Parity.lean#L34) gives $p_{N+1}=O(N\log N)$. Thus $O_N/N\to0$ and $E_N/N\to1$. The argument allows infinitely many exceptions. It leaves eventual monotonicity and the stronger pointwise questions about A182126 open.

## Verification

With Git, elan and Python 3.9 or later, run these commands from this directory.

```sh
lake exe cache get
python3 verify.py
shasum -a 256 -c SHA256SUMS
```

To reuse the cache of another Lake project at [the same Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), run `python3 verify.py /absolute/path/to/project`. The script uses Lean 4.36.0, checks the Mathlib revision and compiles the proof in a temporary directory. The [replay program](proofs/ReplayParity.lean) replays the 72,227 declarations reachable from 11 targets in a fresh kernel, compares the results with the originals and permits only `propext`, `Classical.choice` and `Quot.sound`. No Riemann hypothesis is used.

The counting lemmas are extracted from the author's local `RunNoriPrimes` and `RunNoriIndex` modules. The checker adapts `RunTulsiReplay` from the same project, based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). The [Apache license](LICENSE.goldbach-local) is included. OpenAI Codex assisted with the proof, formalization, verification and exposition.
