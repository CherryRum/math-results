# Unavoidable sums and the primes between consecutive squares

Yulin Liu · 30 December 2026 · [中文](README.zh-CN.md)

For a nonempty finite set $A$ of positive integers write

$$
D(A)=(A+A)\setminus(A\cdot A),\qquad
F_A(s)=\#\{(a,b)\in A^2:a+b=s,\ s\notin A\cdot A\}.
$$

Repetitions are allowed. Thus $D(A)$ records the distinct sums which cannot be written as products of two elements of $A$. The function $F_A$ counts their ordered representations. A Toad set has $D(A)=\varnothing$.

## Between consecutive squares

Let $n\ge4$, put $K_n=\lceil n^2/2\rceil+n$, and let $P_n$ be the set of primes strictly between $n^2$ and $(n+1)^2$. Every $A\subseteq\{1,\ldots,n^2\}$ of size at least $K_n$ satisfies $P_n\subseteq D(A)$.

Take $A_*$ to consist of all positive odd integers up to $n^2$ and all positive even integers up to $2n$. Then $|A_*|=K_n$ and $D(A_*)=P_n$. In particular

$$
\min_{|A|\ge K_n}|D(A)|=\pi((n+1)^2)-\pi(n^2).
$$

The same $A_*$ minimizes every $F_A(s)$ simultaneously. The minimum is $2K_n+1-s$ for $s\in P_n$ and zero otherwise. The least defect set is unique. The theorem does not require uniqueness of the minimizing set.

For example, any choice of at least 24 integers from 1 through 36 gives at least 12, 8, 6 and 2 ordered pairs summing to 37, 41, 43 and 47 respectively. None of these sums can be products. The integers from 1 through 23 miss 47 as a sum, so the threshold cannot be decreased by one uniformly in $n$.

## The interval formula

Write $P(M,k)$ for the set of primes in $(M,2k)$. For every $2\le k\le M$,

$$
\bigcap_{\substack{A\subseteq\{1,\ldots,M\}\\|A|=k}}D(A)=P(M,k).
$$

**Proof.** For $p\in P(M,k)$, the sets $A$ and $p-A$ lie in $\{1,\ldots,p-1\}$, so their intersection contains at least $2k+1-p$ points. The intersection counts ordered representations of $p$ as a sum, and $p$ cannot be a product. Conversely, taking $A=\{1,\ldots,k\}$ puts any unavoidable defect $s$ in $[2,2k]$. If $s\le M$, choose a set containing $1,s$. If $s$ is composite, choose a set containing two nontrivial factors with product $s$. Each is at most $s/2\le k$. Hence $s$ is prime, $s>M$ and $s\ne2k$.

**Simultaneous attainment.** Let $E=2(k-\lceil M/2\rceil)$. Suppose $2\le E\le M$ and there exists $2^j\le E$ with $2^jE\ge2M$. The latter condition holds in particular if $(E+1)^2\ge4M$. Let $B$ consist of the positive odd integers up to $M$ and the positive even integers up to $E$. Then $|B|=k$ and, for every $A\subseteq\{1,\ldots,M\}$ of size at least $k$,

$$
D(B)=P(M,k)\subseteq D(A),\qquad
F_A(s)\ge F_B(s)=
\begin{cases}
2k+1-s,&s\in P(M,k),\\
0,&s\notin P(M,k).
\end{cases}
$$

Write an even sum $s\le 2M$ as $2^i u$ with $u$ odd. If $i\le j$, the factors $2^i$ and $u$ are at most $E$ and $M$ respectively. If $i>j$, take the factors $2^j$ and $s/2^j$. The latter is even and at most $E$. An odd composite sum has a pair of proper odd factors at most $M$. An odd prime sum at most $M$ factors as $1\cdot s$, and all other odd prime sums lie in the window.

For each $p\in P(M,k)$ the sets $B$ and $p-B$ together cover $\{1,\ldots,p-1\}$. This gives equality in the reflection count. It also proves that $B$ minimizes every finite sum with nonnegative integer weights on the failure counts.

**Stability.** If $t$ integers are absent from $A$ between $1$ and $p-M-1$ inclusive, both $x$ and $p-x$ are uncovered for each such omission $x$. Consequently

$$
F_A(p)-F_B(p)\ge 2(|A|-k)+2t.
$$

For a nonempty prime window, equality $F_A(s)=F_B(s)$ for every $s$ holds precisely when $|A|=k$, $D(A)=P(M,k)$ and $A\cup(p-A)$ covers $\{1,\ldots,p-1\}$ for every $p\in P(M,k)$.

## Pointwise equivalences

* For $n\ge4$, Legendre's assertion at $n$ holds exactly when every Toad set in $\{1,\ldots,n^2\}$ has cardinality less than $K_n$.
* For consecutive primes $M<q$ with $M\ge5$, put $r=\lfloor(\lfloor\sqrt{4M-1}\rfloor+1)/2\rfloor$. Then $\sqrt q-\sqrt M<1$ holds exactly when every Toad set in $\{1,\ldots,M\}$ has cardinality less than $(M+1)/2+r$. The inequalities $(2r-1)^2<4M\le(2r+1)^2$ allow us to apply the interval formula with $E=2r$.

[Hexagon 2612.05895, Lemma 2.4 and Proposition 2.5](https://hexagonmath.org/pdf/2612.05895v1#page=3) gives a criterion for zero defect of a particular template and deduces eventual forms of both prime conjectures from Toad finiteness. The extremal formulation here quantifies over arbitrary subsets of prescribed size and also gives the individual multiplicities. Legendre's conjecture, Andrica's conjecture and Toad finiteness remain open.

## Lean files

| Module | Principal theorems |
|---|---|
| [Extremal.lean](proofs/Extremal.lean) | minimum_defect, minimum_count, profile, minimizes, legendre_iff |
| [Unavoidable.lean](proofs/Unavoidable.lean) | unavoidable, sharp_at_six |
| [Interval.lean](proofs/Interval.lean) | least_window, model_minimizes, minimum_weight, prime_iff |
| [Stability.lean](proofs/Stability.lean) | slack, penalty, forced_prefix, optimal_iff |
| [Andrica.lean](proofs/Andrica.lean) | root_cutoff, andrica_iff, adjacent_iff |

The files use eight finite modules from the author's [Toad maxima project](https://github.com/CherryRum/math-results/tree/studies-v1.2.0/results/toad-maxima/proofs). They compile under Lean 4.36.0 without the Riemann hypothesis or analytic short-interval estimates. OpenAI Codex assisted with the derivation, formalization and exposition. No claim of priority is made.

## Reproduction

[Compilation](logs/rebuild.log) · [Kernel replay](logs/replay.log) · [Provenance and license](NOTICE.md)

The replay compared 13,569 declarations reachable from 31 targets in an empty kernel. Only propext, Classical.choice and Quot.sound occur as axioms. With Git and elan installed, run the following in this directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

If another Lake project uses the same pinned Mathlib revision, the following command reuses its dependencies.

~~~sh
bash verify.sh /absolute/path/to/lake/project
~~~
