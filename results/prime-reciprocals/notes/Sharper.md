# Appendix. A sharper concentration bound near positive integers

Yulin Liu · 30 December 2026 · Paper argument for independent review

This appendix strengthens the estimates in Sections 2 and 4 of [the threshold note](Threshold.md). It gives a separate argument. The Lean certificate for the finite estimate in Section 2 does not cover the improvement below.

## A.1. Statement

Let $X\ge2$, $0<\delta\le 1/3$ and $S(n)=\sum_{p\mid n}1/p$, counting each prime once and setting $S(1)=0$. Define

$$
E(X,\delta)=\#\{1\le n\le 2X:\ |S(n)-k|\le\delta
                    \text{ for some integer }k\ge1\}.
$$

Put $R=\max\{r\in\mathbb Z_{\ge0}:(r+1)!\le 2X\}$, $J_*=2R$ and let $p_i$ denote the $i$th prime, starting at $p_1=2$. Then

$$
E(X,\delta)\le 32X\sqrt{\delta J_*}
           \prod_{i=1}^{R}(1-1/p_i)^{-1}.
\tag{A.1}
$$

In particular, uniformly in $\delta$ as $X\to\infty$,

$$
\boxed{E(X,\delta)\ll X\sqrt{\delta}\,
                    \sqrt{\log X\,\log\log X}.}
\tag{A.2}
$$

Two choices account for the saving. We allow several possible denominators in each size range, balancing their number against the number of cofactors. To count repeated prime factors we use integers supported on the first $R$ primes.

## A.2. A balanced range for the denominator

We have $R\ge1$. If $\delta J_*\ge1$, the trivial bound $2X$ proves (A.1). Suppose henceforth that $\delta J_*<1$. Write

$$
y=\frac1{2\sqrt\delta},\qquad z=y\sqrt{J_*}.
$$

Then $z>J_*/2\ge1$ and $\delta z<1/2$. For every squarefree $P>1$, the rational $S(P)$ has reduced denominator $P$. Indeed $P S(P)=\sum_{p\mid P}P/p$ is nonzero modulo each prime dividing $P$. The assertion on the denominator also holds for $P=1$. In particular $|k-S(P)|\ge 1/P$ for every integer $k\ge1$, including when $P=1$.

Fix an integer counted by $E(X,\delta)$. The integer $1$ is excluded by $\delta<1$. Put $N=\operatorname{rad}(n)$ and $K=\omega(n)$. The $i$th smallest prime factor is at least $i+1$, so $(K+1)!\le N\le 2X$ and $K\le R$. Since $S(n)=S(N)$, we have $N\ge1/\delta>z$.

Multiply the distinct prime factors of $N$ in increasing order until the product first reaches or exceeds $z$. At each earlier product $P<z$, with next prime $p$,

$$
\frac1P\le |k-S(P)|\le\delta+S(N/P)\le\delta+\frac Kp.
$$

Hence $p\le 2KP\le J_*P$. For each prefix product $P$ up to and including the stopping product, the intervals $[w,J_*w]$ for $w\mid P$ cover $[1,J_*P]$. This holds at $P=1$. On adjoining $p$ one adds a copy of the cover multiplied by $p$, starting at $p\le J_*P$ and ending at $J_*Pp$. Applying this observation at the stopping product gives a squarefree divisor $W$ of $N$ such that

$$
\frac{y}{\sqrt{J_*}}=\frac z{J_*}\le W\le z=y\sqrt{J_*}.
\tag{A.3}
$$

Choose one such divisor per $n$, for instance the largest.

## A.3. Keeping all powers of a prime on the same side

Define

$$
T=\prod_{\substack{p^a\parallel n\\p\nmid W}}p^a,\qquad
u=\frac{n}{TW}.
$$

Then $(T,W)=1$, every prime factor of $u$ divides $W$, and $S(n)=S(T)+S(W)$. This identity is why we removed full prime powers from $T$.

Write $W=q_1\cdots q_s$ with $q_1<\dots<q_s$, and $u=\prod_{i=1}^s q_i^{b_i}$ with $b_i\ge0$. Replace $u$ by

$$
v=\prod_{i=1}^s p_i^{b_i}.
$$

The empty product is allowed. As $s\le R$ and $p_i\le q_i$, the prime factors of $v$ belong to $\{p_1,\ldots,p_R\}$ and $v\le u$. Given $W$ and $v$, the exponents $b_i$ recover $u$ uniquely. Thus the triple $(T,v,W)$ determines $n$, and

$$
Tv\le n/W\le 2X/W.
\tag{A.4}
$$

## A.4. Counting the possible denominators

Group the choices in (A.3) by $2^j y\le W<2^{j+1}y$ with $j\in\mathbb Z$. For fixed $T$ the numbers $S(W)-k$ lie in an interval of length $2\delta$ centered at $-S(T)$. The integer $k$ can vary with $W$. Distinct squarefree denominators give distinct rationals after any integer translations, so two such values differ by at least $1/(W_1W_2)$. Thus for any fixed $T,v,j$ there are at most

$$
1+2\delta(2^{j+1}y)^2=1+2\cdot 4^j
$$

choices of $W$. The interval here is an ordinary real interval, so there is no issue of wrapping at an integer.

For each allowed $v$, (A.4) leaves at most $2X/(2^j y v)$ choices of $T$. Summing the geometric series in the exponents of $v$ gives a contribution at most

$$
\frac{2X}{y}\left(2^{-j}+2\cdot 2^j\right)
          \prod_{i=1}^R(1-1/p_i)^{-1}.
$$

Every contributing index satisfies $2^j\le\sqrt{J_*}$ and $2^{-j}<2\sqrt{J_*}$. The sum of $2^j$ is at most $2\sqrt{J_*}$ and that of $2^{-j}$ is at most $4\sqrt{J_*}$. Since $2X/y=4X\sqrt\delta$, this proves (A.1).

## A.5. Elementary estimates for the two remaining factors

The last half of the factors in $(R+1)!$ give $R\ll\log X/\log\log X$ for large $X$. Indeed if $R>\sqrt{\log X}$, then $(R/2)\log(R/2)\le\log(2X)$ and $\log(R/2)\gg\log\log X$. Smaller $R$ already satisfy the bound.

For completeness, $p_R\le8R^2$. For an integer $m\ge1$ we have

$$
2^m\le\binom{2m}{m}\le(2m)^{\pi(2m)}.
$$

The first inequality follows by multiplying $(m+i)/i\ge2$ for $1\le i\le m$. For the second, every power $p^a\le2m$ contributes either zero or one to the exponent of $p$ through $\lfloor 2m/p^a\rfloor-2\lfloor m/p^a\rfloor$. Hence the entire power of each prime dividing the binomial coefficient is at most $2m$. Taking $m=4R^2$ gives $\pi(8R^2)\ge R$ since $2^{4R}\ge8R^2$ for $R\ge1$.

Let $w=p_R$ and $\sigma=1+1/\log w$. We have

$$
\log\prod_{p\le w}\frac{1-p^{-\sigma}}{1-p^{-1}}
\le\frac1{\log w}\sum_{p\le w}\frac{\log p}{p-1}\le4.
$$

The first step uses $\log(1+a)\le a$ and $1-\exp(-a)\le a$ for $a\ge0$. For the second, $\log(w!)\ge\sum_{p\le w}\lfloor w/p\rfloor\log p$ and $\lfloor w/p\rfloor\ge w/(2p)$ give $\sum_{p\le w}(\log p)/p\le2\log w$. Finally

$$
\prod_{p\le w}(1-p^{-\sigma})^{-1}
\le\sum_{j\ge1}j^{-\sigma}\le1+\log w.
$$

It follows that the product in (A.1) is $O(\log(2R))$. This proves (A.2).

## A.6. Consequences near the threshold

Use the notation of the threshold note, with $L=\log X$ and $C_A(X)$ counting composite $X<n\le2X$ with $\sqrt n\,\|S(n)\|\le A$. For $0<A<X^{1/6}$ the positive-integer contribution is at most

$$
E(X,A/\sqrt X)\ll \sqrt A\,X^{3/4}\sqrt{L\log L}.
$$

For $0\le A\le2$ this gives $C_A(X)\ll X^{3/4}\sqrt{L\log L}$, since the zero branch contributes at most $\sqrt{2X}$ for large $X$. At $A=0$ the reduced denominator argument gives an empty set.

For $2<A<X^{1/6}$ put $\lambda=\exp(2\operatorname{arcosh}(A/2))$. The asymptotic in Section 4 holds under the weaker condition

$$
\frac{(A-2)\sqrt X}{L^5\log L}\longrightarrow\infty.
\tag{A.5}
$$

Indeed, the zero branch consists of prime squares and products $pq$ of distinct primes $p<q\le\lambda p$. At least three prime factors counted with multiplicity would give $\sqrt n\,S(n)\ge n^{1/6}>A$. For the distinct-prime products, (A.5) implies $\lambda>1+X^{-5/12}$ for large $X$, since $\lambda-1\sim2\sqrt{A-2}$ as $A\downarrow2$. Also $\lambda<A^2<X^{1/3}$. Applying [Saad Eddin and Suzuki, Theorem 4, p. 4](https://arxiv.org/pdf/1908.09503#page=4) at $X$ and $2X$ with the same $\lambda$ gives, as in Section 4, the main term

$$
\frac X L\log\frac{L+\log\lambda}{L-\log\lambda}.
$$

For $2<A\le3$ this is $\gg\sqrt{A-2}\,X/L^2$, which dominates $X^{3/4}\sqrt{L\log L}$ by (A.5). For $3<A<X^{1/6}$ it is $\gg X/L^2$, which dominates $X^{5/6}\sqrt{L\log L}$. The square contribution is negligible in both ranges. In particular, if $A=2+\epsilon$ with $\epsilon\to0$ and (A.5) holds, then $C_A(X)\sim4\sqrt{\epsilon}\,X/L^2$.

This argument leaves open the sharp size of the positive-integer contribution. It uses no hypothesis on zeta zeros. OpenAI Codex assisted with the derivation and writing. No claim of priority is made.
