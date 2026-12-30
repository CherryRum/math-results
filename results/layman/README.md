# A modulo-twelve criterion for the Gilbreath transform of Sophie Germain primes

**Yulin Liu** · 30 December 2026 · [中文](README.zh-CN.md) · [Verification log](verification.log)

John W. Layman's 2003 conjecture in [OEIS A080209](https://oeis.org/A080209) concerns the primes $p$ for which $2p+1$ is also prime. List them in increasing order and start at index zero.

$$
p_0,p_1,p_2,\ldots=2,3,5,11,23,29,41,\ldots
$$

Replace each row by its adjacent absolute differences. Let $G_j,H_j$ denote the first two entries in row $j$ whenever defined. Row zero is the input. Layman's conjecture asserts that $G_j\in\{1,3\}$ for all positive orders. In the OEIS numbering, $G_j$ is term $j+1$.

## Three restrictions on the leading entries

* [No adjacent multiples of three](proofs/Pattern.lean). For $j\ge1$, the two entries $G_j,G_{j+1}$ cannot both be divisible by three. This is unconditional and in particular rules out consecutive threes.
* [Reduction modulo twelve](proofs/Shadow.lean). Given any prefix of at least three terms, replace each input by its least nonnegative residue modulo twelve. All positive-order leading entries of this new triangle belong to $\{1,3\}$. The original prefix satisfies Layman's conjecture exactly when the leading entries of the two triangles agree at every order.
* [Powers of two](proofs/Powers.lean). Let $t=2^m$. If Layman's conjecture holds through order $t+1$, then

$$
\begin{aligned}
p_{t+1}\equiv 5\pmod{12}&\Longrightarrow G_{t+1}=1,\\
p_{t+1}\equiv 11\pmod{12}&\Longrightarrow G_t+G_{t+1}=4.
\end{aligned}
$$

For instance $p_3=11$ gives the second case at $t=2$, with $G_2=1$ and $G_3=3$.

## Proof

After $2$ and $3$ each term is $5$ modulo $6$, since otherwise either $p$ or $2p+1$ would be divisible by $3$. Put $a_i=(p_{i+2}-5)/6$. Let $D_j$ denote the first entry of its row of order $j$. For a prefix with $n+3$ terms, the recurrences for $1\le j\le n$ are

$$
H_1=2,\qquad H_{j+1}=|6D_j-H_j|,\qquad G_{j+1}=|H_j-G_j|.
$$

The last recurrence also holds for $j=n+1$. Hence $H_j$ is always $2$ or $4$ modulo $6$ for $j\ge1$. Two adjacent multiples of three on the left would force $3\mid H_j$.

While the $D_j$ are binary, the second entries stay in $\{2,4\}$ and the leading entries stay in $\{1,3\}$. If $j$ is the first positive order with $D_j\ge2$, then the first failure occurs at order $j+2$, with

$$
G_{j+2}=6D_j-H_j-G_{j+1}\ge5.
$$

Equivalently, all positive-order leading entries for the sequence $2,2a_0+3,2a_1+3,\ldots$ must be one. Indeed, after its first term the positive-order differences have the corresponding leading entries $2D_j$, so a leading one survives precisely if $D_j$ is binary. This auxiliary sequence may contain composite numbers. See [the equivalences and first failure identity](proofs/Layman.lean).

Replacing $p_i$ by its residue modulo twelve replaces $a_i$ by its parity. Absolute differences preserve equality modulo two, so the two versions of $D_j$ agree whenever the original one is binary. The recurrences then give the same leading entries. For $t=2^m$, induction on $m$ gives $H_t+3\equiv p_{t+1}\pmod 4$. The induction uses the fact that the difference of same-parity integers is unchanged modulo four by reversing its sign. Substitution of the two admissible second entries gives the displayed rule.

## Finite verification

[The checked theorem](proofs/Result.lean) proves that exactly 514 Sophie Germain primes lie below 36,257 and that their increasing list satisfies the restriction at all 513 positive orders. The [trial division test](proofs/Sieve.lean) and [soundness proof](proofs/Sound.lean) certify the enumeration and the order of the input. After 73 steps all entries of the normalized row are binary, so all subsequent rows remain binary. [The computation](proofs/Certificate.lean) uses kernel reduction. No external prime table is needed.

The general statements use finite prefixes. Neither the conjecture for all orders nor infinitude of Sophie Germain primes follows from this computation.

Lean 4.36.0 compiled all nine proof modules. [The replay checker](proofs/Replay.lean) replayed 3,980 declarations for 11 targets in an empty kernel. The only axioms were propext, Classical.choice and Quot.sound. The certificate uses several gigabytes of memory during compilation and replay.

With Git, elan and Python 3.9 or later installed, run the following in this directory.

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
~~~

To reuse an existing Lake project with the pinned Mathlib revision, replace the last two commands with the following.

~~~sh
python3 verify.py /absolute/path/to/lake/project
~~~

[AbsoluteDifferences.lean](proofs/AbsoluteDifferences.lean) and the checker are based on the author's [earlier work on primes in arithmetic progressions](https://github.com/CherryRum/math-results/tree/studies-v1.2.0/results/gilbreath-progressions). The checker adapts RunChitaReplay and RunTulsiReplay. See [the license](LICENSE.goldbach-local). OpenAI Codex assisted with the derivation, formalization, tests and writing. No claim of priority or computational record is made.
