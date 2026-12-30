# Concentration of the limiting law of reciprocal prime-divisor sums

Yulin Liu · 30 December 2026 · Research note for review

## 1. The concentration constant

For a fixed positive integer $k$, put
$$
S_k(n)=\sum_{p\mid n}p^{-k},\qquad S_k(1)=0.
$$
The sum runs over distinct prime divisors. Let $(B_p)_p$ be independent Bernoulli variables with $\Pr(B_p=1)=1/p$. Write
$$
Z_k=\sum_p B_p p^{-k},\qquad
Q_k(\varepsilon)=\sup_{t\in\mathbb R}\Pr(t\le Z_k\le t+\varepsilon).
$$
The series converges almost surely by finiteness of its expectation. Its law is the limiting distribution of $S_k(n)$ for uniform $1\le n\le x$ as $x\to\infty$. Indeed, the Chinese remainder theorem gives convergence in distribution after truncation at any fixed prime bound $y$. In each model the mean discarded tail is at most $\sum_{p>y}p^{-k-1}$, which tends to zero. Testing against bounded Lipschitz functions proves weak convergence.

**Theorem.** As $\varepsilon\downarrow0$,
$$
Q_k(\varepsilon)
=\frac{k e^{-\gamma}}{\log(1/\varepsilon)}
 + O_k\!\left(\frac{1}{\log^2(1/\varepsilon)}\right),
\tag{1}
$$
where $\gamma$ is Euler's constant. The intervals $[0,\varepsilon]$ and $[2^{-k},2^{-k}+\varepsilon]$ both give this asymptotic. More generally, at a fixed real $t$,
$$
\lim_{\varepsilon\downarrow0}\log(1/\varepsilon)\Pr(t\le Z_k\le t+\varepsilon)=
\begin{cases}
 k e^{-\gamma}/\varphi(b),&t=S_k(b),\ b\ \text{squarefree},\\
 0,&t\notin S_k(\mathbb N).
\end{cases}
\tag{2}
$$
At every fixed $t$, the corresponding left-hand interval $[t-\varepsilon,t]$ has limit zero after the same normalization.

The problem here concerns the limiting distribution. It takes the limit in $x$ before shrinking the interval. For finite dyadic samples and radii that shrink with the sample, see the separate [note on rational centres](Rational.md).

The classical Erdős–Kátai estimate, as stated in [Koukoulopoulos, *On the concentration of certain additive functions*, Theorem 1.1](https://dms.umontreal.ca/~koukoulo/documents/publications/addfncs.pdf#page=2), gives the order $1/\log(1/\varepsilon)$ for these weights. The prime-value separation follows from the mean value theorem and the tail condition follows from $\sum_{p>y}p^{-k-1}\ll_k y^{-k}$. Related work includes [de la Bretèche and Tenenbaum on concentration bounds](https://tenenb.perso.math.cnrs.fr/PPP/conc-fas.pdf) and [Tenenbaum on the modulus of continuity at prescribed points](https://tenenb.perso.math.cnrs.fr/PPP/note-distr-add.pdf). The argument below identifies a leading constant using the exact denominators of the finite sums. No claim of priority is made.

## 2. A short interval estimate for a single prime

Set $\lambda=\varepsilon^{-1/k}$, $L=\log\lambda$, $Y=\sqrt\lambda/3$ and $H=\lambda^{1/6}$. All estimates below hold for sufficiently large $\lambda$ in terms of $k$. We first show that for any interval $I$ of length $\varepsilon$,
$$
\sum_{\substack{Y<p\le\lambda\\p^{-k}\in I}}\frac1{p-1}\ll_k\frac1L.
\tag{3}
$$

Partition $(Y,\lambda]$ into dyadic pieces $(P,2P]$ with $P=\lambda/2^{j+1}$, cutting off the last piece at $Y$. In particular $\log P\asymp L$. The candidate primes in a piece span an interval of length at most
$$
h=\frac{(2P)^{k+1}}{k\lambda^k}
$$
by the mean value theorem. Let $U,V$ be the smallest and largest candidate primes, if any, and $m=V-U+1\le1+h$. If $h<1$, the weight is $O(1/P)$. If $h\ge P/4$, then $P/\lambda\gg_k1$, so only $O_k(1)$ pieces arise and Chebyshev's prime bound gives $O(1/L)$ per piece.

Otherwise $1\le h<P/4$ and $m<P$. Each candidate prime divides $\binom{V}{m}$, since it occurs in the numerator $U\cdots V$ and is larger than $m$. Consequently the number of candidates times $\log P$ is bounded by
$$
\log\binom{V}{m}\le m\log(2eP/m)\le 2h\log(eP/h),
$$
using monotonicity of the middle expression up to $2P$. The weight on this piece is
$$
\ll_k\frac{(P/\lambda)^k(1+\log(\lambda/P))}{L}.
$$
The sum over $j$ converges geometrically with a linear factor. The pieces with $h<1$ contribute $O(1/Y)$. This proves (3) without a short-interval sieve.

## 3. Isolating a single small denominator

Let $N=\prod_{p\le Y:B_p=1}p$, and set $R=\sum_{p>Y}B_p p^{-k}$. These variables are independent. For $M_y=\prod_{p\le y}(1-1/p)$ and $P_y=\prod_{p\le y}p$ we have
$$
\Pr(N=d)=\frac{M_Y}{\varphi(d)}\quad(d\mid P_Y),\qquad
\sum_{d\mid P_Y}\frac1{\varphi(d)}=\frac1{M_Y}.
\tag{4}
$$
For squarefree $d$, the rational number $S_k(d)$ has reduced denominator $d^k$. After multiplication by $d^k$, only the summand corresponding to $p$ is nonzero modulo each prime $p\mid d$. This includes $d=1$ under the convention $S_k(1)=0$.

Fix an interval $I=[t,t+\varepsilon]$. If $N\ge H$, some divisor $W\mid N$ lies in $[H,Y]$. Indeed, take a single prime of this size if present. Otherwise an increasing product first reaching $H$ is below $H^2\le Y$. Write $N=CW$. Conditional on the tail $R$, for each $C$ there is at most one $W$ with
$$
S_k(W)\in I-R-S_k(C).
$$
Distinct possibilities would differ by at least $Y^{-2k}>\varepsilon$. Since $C$ and $W$ are coprime, (4) gives, uniformly in the tail,
$$
\Pr(Z_k\in I,\ N\ge H\mid R)
\le M_Y\sum_{C\mid P_Y}\frac1{\varphi(C)}
             \sup_{\substack{W\ge H\\W\ {\rm squarefree}}}\frac1{\varphi(W)}
\ll H^{-1/2}.
\tag{5}
$$
Here $\varphi(W)\ge\sqrt{W/2}$ follows by multiplying $p-1\ge\sqrt p$ for $p\ge3$.

The tail has expectation $O_k(Y^{-k}/\log Y)$ by Chebyshev's bound and dyadic summation. Thus with $\tau=H^{-2k}/4$,
$$
\Pr(R>\tau)\ll_k (H^2/Y)^k/\log Y.
\tag{6}
$$
Both (5) and (6) are $O_k(L^{-2})$. For $N<H$ and $R\le\tau$ we must have $S_k(N)\in[t-\tau,t+\varepsilon]$, whose length is strictly less than $H^{-2k}$. The denominator argument now gives at most one possible squarefree $D<H$ for $N$. This $D$ depends only on $t,\varepsilon,k$, not on the realized tail. If there is no such $D$, the probability is already $O_k(L^{-2})$.

## 4. The remaining primes

Suppose $D$ exists. Write $J=I-S_k(D)$. To handle the portion with a selected prime in $(Y,\lambda]$, let $R^{(p)}=R-B_pp^{-k}$. For each $p$ independence gives
$$
\Pr(B_p=1,\ R\in J)
=\frac{1}{p-1}\Pr(B_p=0,\ R^{(p)}+p^{-k}\in J).
$$
On the right $R^{(p)}=R$ when $B_p=0$. Hence the union bound and (3) give
$$
\Pr(R\in J,\ \exists\,Y<p\le\lambda:\ B_p=1)
\le \mathbb E\!\sum_{\substack{Y<p\le\lambda\\B_p=0,\ p^{-k}\in J-R}}
                        \frac1{p-1}
\ll_k L^{-1}.
$$
The essential point is that the interval $J-R$ is now common to all primes in each configuration. Multiplication by the independent factor $\Pr(N=D)=M_Y/\varphi(D)\ll 1/L$ makes this contribution $O_k(L^{-2})$ by Mertens' product theorem.

On the remaining event the primes selected up to $\lambda$ have product $D$. Put $R_\lambda=\sum_{p>\lambda}B_p p^{-k}$. From (4)–(6) and independence we obtain the uniform formula
$$
\Pr(Z_k\in I)=\frac{M_\lambda}{\varphi(D)}
                   \Pr(R_\lambda\in I-S_k(D))+O_k(L^{-2}).
\tag{7}
$$
The main term is read as zero if there is no candidate. In particular the upper bound is $M_\lambda+O_k(L^{-2})$. For $I=[0,\varepsilon]$ the event of no selected primes up to $\lambda$ and $R_\lambda\le\varepsilon$ has probability $M_\lambda(1-O_k(L^{-1}))$, since $\mathbb E R_\lambda\ll_k\lambda^{-k}/L$ and $\varepsilon=\lambda^{-k}$. The classical Mertens product estimate $M_\lambda=e^{-\gamma}/L+O(L^{-2})$ now proves (1).

At $t=S_k(b)$, with $b$ fixed and squarefree, the unique candidate for either adjacent interval is $b$ for large $\lambda$. The preceding tail estimate gives (2) on the right. On the left $R_\lambda$ would have to vanish, an event of probability zero by divergence of $\sum_p1/p$. If $t$ is not a value of $S_k$, the candidate $D$, whenever present for either interval, tends to infinity. Otherwise a fixed finite denominator recurs along a subsequence and forces $t=S_k(D)$. The estimate $\varphi(D)\ge\sqrt{D/2}$ and (7) complete the proof.

**Verification status.** This is a paper argument. The proof uses Chebyshev's bound for primes and Mertens' product theorem. Neither the theorem nor its proof is certified here in Lean. OpenAI Codex assisted with the derivation, literature search and drafting.
