# How often can a Toad set have a given maximum?

**Yulin Liu** · 30 December 2026 · [中文](README.zh-CN.md) · [Main theorem](proofs/Scarcity.lean#L131) · [Replay log](logs/replay.log)

[Conjecture 1.2](https://hexagonmath.org/pdf/2612.05895v1#page=1) asks whether there are only finitely many nonempty finite sets $A$ of positive integers satisfying $A+A\subseteq A\cdot A$. Repetitions are allowed on each side. Write $M=\max A$ and suppose at most $t$ odd integers from $1$ to $M$ are missing from $A$.

Let $T(X,t)$ count the distinct integers in $[X,2X]$ which occur as maxima of such sets. Let $P(X,t)$ count the primes among those maxima. A maximum with several witnesses is counted once.

## The bound

Put $N=\lfloor\sqrt X\rfloor$ and $B=\lfloor N^{79/100}\rfloor+1$. For every sufficiently large integer $X$ and every nonnegative integer $t$ satisfying $8t\log N\le N$,

$$
T(X,t)\le (\lfloor\sqrt{2X}\rfloor+1)B,\qquad
P(X,t)\le (t+1)B.
$$

In particular the two bounds are $O(X^{0.895})$ and $O((t+1)X^{0.395})$. This proves sparsity for the specified class. The finiteness question remains open.

## Why primes enter the argument

Let $E$ be the largest even member of $A$. Such a member exists since $M+M$ must be a product in $A$. If $q$ is prime and $M<q\le M+E$, then $q-E$ is a positive odd integer at most $M$. It must be missing from $A$. Otherwise $q$ would be a sum and hence a product of two elements of $A$, both strictly below $q$.

For example, in [Example 1.3](https://hexagonmath.org/pdf/2612.05895v1#page=2), the maximum is $113$, the largest even member is $16$, and the prime $127$ forces the omission of $111=127-16$.

1. [Obstruction](proofs/Obstruction.lean#L114) uses the earlier finite estimates on $E$ to show that $M\ge16$ and $2t\le\lfloor\sqrt M\rfloor$ imply $\pi(M+\lfloor\sqrt M\rfloor)-\pi(M)\le t$.
2. [Forward](proofs/Forward.lean#L41) partitions the possible maxima by their residues modulo $\lfloor\sqrt{2X}\rfloor+1$. The associated windows in each class are disjoint. For prime maxima one can partition by $\pi(M)$ modulo $t+1$, since an overlap within a class would give at least $t+1$ primes in the earlier window.
3. [Scarcity](proofs/Scarcity.lean#L97) uses auxiliary short-interval estimates from [A111252](proofs/A111252.lean#L34656) to bound the number of disjoint windows by $B$. Each such window contributes at least $N$ to the increase of a monotone function whose total increase is at most $N^{1.79}$.

The [Chinese note](README.zh-CN.md) also discusses two possible extensions using external estimates by [Järviniemi](https://arxiv.org/pdf/2212.10965v2#page=11) and [Li](https://arxiv.org/pdf/2407.05651v6#page=2). The Lean theorem above is independent of those extensions.

## Verification

Run the following commands in this directory with Git and elan installed.

~~~sh
lake exe cache get
bash verify.sh
~~~

An existing project at the pinned Mathlib revision can supply the cache. In this case run **bash verify.sh /absolute/path/to/project**. The script checks the file hashes, compiles the sources including A111252, and invokes [Replay.lean](proofs/Replay.lean). The large analytic module accounts for most of the compilation time.

[The release check](logs/rebuild.log) rebuilt all 25 modules from source, including A111252. The replay checked 74,410 declarations reachable from eight targets in a fresh Lean 4.36.0 kernel. It used only propext, Classical.choice and Quot.sound. No Riemann hypothesis was assumed. See [provenance](NOTICE.md) and [source checks](logs/versions.log). OpenAI Codex assisted with research, drafting, formalization and tests. No claim of priority is made.
