# A prime tail and its expansion at the lower endpoint

Yulin Liu · Research note for independent review

## 1. Statement and relation to earlier work

Let $k>0$ be fixed. Let the $B_p$ be independent Bernoulli variables indexed by primes with $\Pr(B_p=1)=1/p$. Write
$$
Z_k=\sum_p B_p p^{-k},\qquad R_\lambda=\sum_{p>\lambda} B_p p^{-k},\qquad
M_\lambda=\prod_{p\le\lambda}(1-1/p).
$$
Both sums are finite almost surely because their expectations are finite. Use the parameters
$$
\lambda=\varepsilon^{-1/k},\qquad L=\log\lambda,\qquad A=kL=\log(1/\varepsilon).
$$
All estimates below concern $\varepsilon\downarrow0$. The strict cutoff $p>\lambda$ allows $\lambda$ to be a prime or arbitrarily close to one.

**Theorem.** For each fixed positive integer $m$ there are real constants $f_0,\ldots,f_m$, independent of $k$, for which
$$
\Pr(Z_k\le\varepsilon)
=M_\lambda\Pr(R_\lambda\le\varepsilon)
=M_\lambda\left(\sum_{r=0}^m\frac{f_r}{A^r}
        +O_{k,m}(A^{-m-1})\right).
\tag{1}
$$
In particular,
$$
\Pr(R_\lambda>\varepsilon)=
\frac{\pi^2}{12 k^2 L^2}
-\frac{4\zeta(3)}{3 k^3 L^3}
+O_k(L^{-4}).
\tag{2}
$$
The first equality in (1) is exact. A selected prime $p<\lambda$ already exceeds the threshold. If $p=\lambda$ is selected, equality would require all larger primes to be unselected, which has probability zero since the sum of their reciprocals diverges. Independence now gives the factor $M_\lambda$.

This note concerns the distribution at zero. It does not identify the interval of greatest probability. The tail analysis permits any fixed real $k>0$. Other arguments that use reduced rational denominators of finite sums have their own restrictions on $k$.

**Historical comparison.** Vincent Toulmonde, [*Comportement au voisinage de 1 de la fonction de répartition de φ(n)/n*](https://doi.org/10.1142/S1793042109001414), *International Journal of Number Theory* **5** (2009), 1347–1384, obtained an expansion to every fixed order for the Euler totient distribution near one. This is directly relevant. Put
$$
U=1-\prod_p(1-B_p/p).
$$
Finite prime truncations and the Chinese remainder theorem, followed by the tail bound $\sum_{p>y}p^{-2}$ in expectation, identify the law of $U$ with the limiting law of $1-\varphi(n)/n$. The deterministic bounds
$$
1-e^{-Z_1}\le U\le Z_1
$$
imply
$$
\Pr(U<1-e^{-\varepsilon})\le\Pr(Z_1\le\varepsilon)
      \le\Pr(U<\varepsilon+\varepsilon^2).
$$
Both endpoints differ from $\varepsilon$ by $O(\varepsilon^2)$, so either has the same expansion in inverse powers of $\log(1/\varepsilon)$ to every fixed order. In particular, existence of the endpoint expansion for $k=1$ already follows from that work. Below we give an independent derivation for all $k>0$ and a recursion for the coefficients. No priority claim is made.

## 2. Replacing discrete jumps by a continuous process

The only quantitative prime input needed in the proof is the classical prime number theorem with remainder
$$
\pi(x)=\operatorname{Li}(x)+O\big(x\exp(-c\sqrt{\log x})\big)
$$
for some $c>0$. For a stronger explicit version see [Fiori, Kadiri and Swidinsky, equation (3)](https://arxiv.org/pdf/2206.12557#page=2). Partial summation yields, uniformly for $v\ge\lambda$,
$$
\sum_{\lambda<p\le v}\frac1p
=\log\frac{\log v}{\log\lambda}+O(e^{-c_1\sqrt L}).
\tag{3}
$$
Indeed the two endpoint remainders are $O(e^{-c\sqrt L})$, and the integral error is bounded by a constant times $\int_L^\infty e^{-c\sqrt w}\,dw$. The factor polynomial in $\sqrt L$ can be absorbed by decreasing the positive constant $c_1$.

Let $\nu_A$ be the measure on $(0,1]$ with density
$$
\nu_A(du)=\frac{du}{u(A-\log u)}.
$$
Let $S_A$ be the sum of the points of a Poisson point process with this intensity. Its expectation is $\int_0^1du/(A-\log u)\le1/A$. Almost surely $S_A>0$ because the intensity has infinite total mass. Define
$$
F(A)=\Pr(S_A\le1).
$$
We prove
$$
\Pr(R_\lambda\le\varepsilon)=F(A)+O_k(e^{-c_2\sqrt L}).
\tag{4}
$$

First, replace each $B_p$ for $p>\lambda$ by an independent Poisson variable of mean $1/p$. The total variation distance for one replacement is $O(p^{-2})$, by comparing the probabilities of zero, one, and two or more. Couple each pair independently and sum the mismatch probabilities. The probability of any mismatch is $O(1/\lambda)$. The resulting normalized sum has the law of the sum of a Poisson process with atomic intensity
$$
\nu_\lambda^*=\sum_{p>\lambda}p^{-1}\delta_{(\lambda/p)^k}.
$$

Next, for $0<t\le1$, let $D_*(t)=\nu_\lambda^*([t,1])$ and $D_A(t)=\nu_A([t,1])$. In (3) set $v=\lambda t^{-1/k}$ to get
$$
D_*(t)=\log\left(1+\frac{\log(1/t)}{A}\right)+O(e^{-c_1\sqrt L})
      =D_A(t)+O(e^{-c_1\sqrt L}).
$$
The error is uniform down to $t=0$ in the sense of a supremum over $0<t\le1$.

For either intensity, map each point $r$ of the same rate-one Poisson process on $(0,\infty)$ to $\sup\{t\in(0,1]:D(t)\ge r\}$. The number of resulting points at least $t$ is the number of original points in $(0,D(t)]$, up to irrelevant endpoint conventions. Disjoint image intervals have independent counts, so this realizes both prescribed processes, including multiplicities for the atomic one. If $S_*$ is the resulting discrete sum, then integration of the counts above $t$ gives
$$
\mathbb E|S_*-S_A|
\le\int_0^1 |D_*(t)-D_A(t)|\,dt
\ll e^{-c_1\sqrt L}.
\tag{5}
$$
Here the absolute difference of the two counts is the count in the interval between the two cumulative intensities, whose expectation is the length of that interval.

To pass from (5) to the event at one, let $\mu_A$ denote the law of $S_A$. For every nonnegative measurable function $g$,
$$
\mathbb E[S_A g(S_A)]
=\int_0^1\frac{\mathbb E[g(S_A+u)]}{A-\log u}\,du.
\tag{6}
$$
For a direct proof, first count only the summands $u>\delta$ in the factor $S_A$ on the left, keeping the full sum inside $g$. Condition on the smaller jumps. The number of jumps in $(\delta,1]$ is Poisson, and given this number their locations are independent with common law proportional to the restricted intensity. Singling out one jump and using $n\Pr(N=n)=\mathbb E[N]\Pr(N=n-1)$ for a Poisson variable yields the right side integrated from $\delta$ to one. Monotone convergence finishes the proof.

By (6), the measure $x\mu_A(dx)$ has a Lebesgue density bounded by $1/A$. In particular, $\mu_A$ has a density $d_A(x)$ on $(0,\infty)$ with
$$
x d_A(x)=\int_{\substack{y\ge0\\0<x-y\le1}}
                  \frac{\mu_A(dy)}{A-\log(x-y)}
\le\frac1A
\quad\text{for almost every }x>0.
\tag{7}
$$
For $0<\eta<1/2$, the probability of $|S_A-1|\le\eta$ is at most $4\eta/A$. Taking $\eta=e^{-c_1\sqrt L/2}$ in this estimate and applying Markov's inequality to (5) proves (4) with a smaller positive constant $c_2$.

The coupling avoids a possible uniformity problem with an unrestricted count of pairs of primes. A single prime just above $\lambda$ can leave an arbitrarily small gap to the threshold. Counting every second jump that exceeds this gap can substantially overcount the probability.

## 3. An exact equation for the continuous tail

Write $G_A(x)=\Pr(S_A\le x)$ and $g(A)=F(A)/A$. For $0<x\le1$ the event $S_A\le x$ requires no jumps larger than $x$. This has probability $A/(A-\log x)$. Independently, dividing all remaining jumps by $x$ gives intensity $\nu_{A-\log x}$. Therefore
$$
G_A(x)=A g(A-\log x).
\tag{8}
$$
Since $G_A$ is absolutely continuous on compact subintervals of $(0,1]$, (8) shows that $g$ is locally absolutely continuous on $(0,\infty)$, by choosing $A$ below any compact interval of parameters. Put $h(B)=-g'(B)$ almost everywhere. Then $h\ge0$ and
$$
x d_A(x)=A h(A-\log x)\qquad(0<x<1)
$$
almost everywhere. Substitute this into (7), set $B=A-\log x$ and write $y=xe^{-t}$. For almost every $B>A$,
$$
h(B)=\int_0^\infty\frac{h(B+t)}{B+\psi(t)}\,dt,\qquad
\psi(t)=-\log(1-e^{-t}).
\tag{9}
$$
For the asymptotic argument it suffices to fix $A=1$ here. As $g(B)\to0$, we have $\int_0^\infty h(B+t)\,dt=g(B)$. Multiplying (9) by $B$ and using $F(B)=B g(B)$ now gives
$$
\boxed{\displaystyle F'(B)=\int_0^\infty h(B+t)
                          \frac{\psi(t)}{B+\psi(t)}\,dt,\qquad
 h(B)=\frac{F(B)}{B^2}-\frac{F'(B)}B.}
\tag{10}
$$
Both identities hold almost everywhere for $B>1$. In particular $0\le h(B)\le B^{-2}$. The limit $F(B)\to1$ follows by Markov's inequality from $\mathbb E S_B\le1/B$. We will integrate (10) to infinity using local absolute continuity.

## 4. The first terms

All integrals $\int_0^\infty t^i\psi(t)^{j+1}\,dt$ for nonnegative integers $i,j$ converge, since $\psi(t)=O(1+|\log t|)$ near zero and $\psi(t)=O(e^{-t})$ at infinity. In particular,
$$
\int_0^\infty\psi(t)\,dt=\zeta(2),\qquad
\int_0^\infty t\psi(t)\,dt=\zeta(3),\qquad
\int_0^\infty\psi(t)^2\,dt=2\zeta(3).
$$
The first two identities follow by expanding $\psi(t)=\sum_{m\ge1}e^{-mt}/m$. The last follows by putting $v=1-e^{-t}$ and integrating $\log^2 v/(1-v)$ on $(0,1)$.

From (10) we have $0\le F'(B)\le\zeta(2)B^{-3}$. Integration gives $F(B)=1+O(B^{-2})$, so $h(B)=B^{-2}+O(B^{-4})$. Substitution back into (10) yields
$$
\begin{aligned}
F'(B)
&=\int_0^\infty\frac{\psi(t)}{(B+t)^2(B+\psi(t))}\,dt+O(B^{-5})\\
&=\frac{\zeta(2)}{B^3}
 -\frac{1}{B^4}\int_0^\infty (2t\psi(t)+\psi(t)^2)\,dt
 +O(B^{-5})\\
&=\frac{\zeta(2)}{B^3}-\frac{4\zeta(3)}{B^4}+O(B^{-5}).
\end{aligned}
$$
Taylor expansion is valid under the integral with the stated remainder because the second derivatives of $(1+u)^{-2}(1+v)^{-1}$ are bounded for $u,v\ge0$, and $\int_0^\infty\psi(t)(t+\psi(t))^2\,dt<\infty$. Integrating from $B$ to infinity gives
$$
F(B)=1-\frac{\zeta(2)}{2 B^2}+\frac{4\zeta(3)}{3 B^3}+O(B^{-4}).
$$
Together with (4), this proves (2). The coefficient $\zeta(2)/2$ also equals the integral of $du\,dv/(2uv)$ over $0<u,v<1$, $u+v>1$. Equation (10) accounts for contributions of all smaller jumps as well.

## 5. Coefficients of arbitrary fixed order

Put $f_0=1$, $f_1=0$ and $I_{ij}=\int_0^\infty t^i\psi(t)^{j+1}\,dt$. For $r\ge2$ the recursion is
$$
-r f_r=\sum_{\substack{n,i,j\ge0\\n+i+j=r-2}}
(n+1) f_n (-1)^{i+j}\binom{n+i+1}{i} I_{ij}.
\tag{11}
$$
To justify this without differentiating any remainder, induct simultaneously on the expansions
$$
F(B)=\sum_{n=0}^m f_n B^{-n}+O_m(B^{-m-1}),\qquad
F'(B)=-\sum_{n=1}^m n f_n B^{-n-1}+O_m(B^{-m-2}).
$$
The derivative estimates are understood almost everywhere. Both hold through $m=1$ by Section 4. The second identity in (10) gives
$$
h(B)=\sum_{n=0}^m(n+1)f_n B^{-n-2}+O_m(B^{-m-3}).
$$
The error here contributes $O_m(B^{-m-4})$ in the integral for $F'$. In the term with index $n$ factor out $B^{-n-3}\psi(t)$ and expand
$$
(1+t/B)^{-n-2}(1+\psi(t)/B)^{-1}
$$
through total degree $m-n$. All partial derivatives of the next order are bounded on the nonnegative quadrant. Thus the integrated remainder in each term is $O_m(B^{-m-4})$ by the moment bounds in Section 4. The coefficient of $B^{-r-1}$ is exactly the right side of (11). This gives the derivative expansion through $m+2$, and integration using $F(\infty)=1$ gives the matching expansion of $F$. Truncating these expansions supplies every intermediate order. The error in (4) is smaller than any fixed inverse power of $A$ for fixed $k$, finishing the proof of (1).

One may replace $M_\lambda$ by $e^{-\gamma}/L$ at every fixed order. In fact (3) gives $\sum_{p\le\lambda}1/p=\log\log\lambda+C+O(e^{-c_1\sqrt L})$ by taking the limit in the upper endpoint. The terms of degree at least two in the logarithm of the product have a tail $O(1/\lambda)$. The classical Mertens product theorem identifies the resulting constant as $e^{-\gamma}$. Thus
$$
\Pr(Z_k\le\varepsilon)=\frac{k e^{-\gamma}}{A}
\left(1-\frac{\pi^2}{12 A^2}+\frac{4\zeta(3)}{3 A^3}+O_k(A^{-4})\right).
$$

**Verification status.** The asymptotic expansion is a paper proof for review. The literature comparison uses the published abstract of Toulmonde's paper. Its full coefficient formulas and possible broader generalizations still merit comparison. The coupling, the almost-everywhere recursion and its higher-order use are the main points for independent mathematical review. No uniformity in a varying $k$ or a growing truncation order is asserted. OpenAI Codex assisted with the derivation, literature search and drafting.
