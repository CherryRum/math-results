# A threshold at two for reciprocal sums of prime divisors

Yulin Liu · 30 December 2026 · Research draft

For an integer $n>1$ let $S(n)=\sum_{p\mid n}1/p$ with one term per distinct prime factor. Write $\|x\|=\min_{k\in\mathbb Z}|x-k|$. We study

$$
C_A(X)=\#\{X<n\le2X:\ n\text{ composite},\quad\sqrt n\,\|S(n)\|\le A\}.
$$

The distinction between prime factors with and without repetition is essential. A prime square $p^2$ gives the scaled value $1$ for large $p$. A product of two distinct primes $p<q$ gives the value $\sqrt{q/p}+\sqrt{p/q}>2$ for large $p$.

## 1. Main result

For $0\le A\le2$,

$$
C_A(X)\ll X^{3/4}(\log X)^2.
$$

For every fixed $A>2$,

$$
C_A(X)\sim 4\operatorname{arcosh}(A/2)\frac X{(\log X)^2}.
$$

The main term comes entirely from products of two distinct primes. The proof uses an elementary estimate for the contribution of positive integers and the ordinary prime number theorem. Section 4 treats varying thresholds using a theorem of Saad Eddin and Suzuki. Section 5 treats other powers using Buchstab's function.

## 2. An elementary estimate near positive integers

Let $Z,Y$ be positive integers and count all $1\le n\le Z$ for which

$$
|S(n)-k|Y^2\le 1/3
$$

for some integer $k\ge1$. Put $S(1)=0$, $J=2\lfloor\log_2 Z\rfloor+2$ and $U=\lfloor JZ/Y\rfloor$. The number of such $n$ is at most

$$
\sum_{d=1}^U\left\lfloor\frac Ud\right\rfloor\le U(\lfloor\log_2 U\rfloor+1).
\tag{1}
$$

The right side is interpreted as zero for $U=0$. The finite bounds correspond to the Lean statements NearInteger.concentration and NearInteger.positive_count.

**A divisor at the right scale.** Write $N=\operatorname{rad}(n)$, $d=n/N$, $K=\omega(n)\le\lfloor\log_2 Z\rfloor$. For every squarefree $P>1$, $S(P)$ has reduced denominator $P$. Indeed the numerator $\sum_{p\mid P}P/p$ is nonzero modulo each prime of $P$. Consequently $|k-S(P)|\ge1/P$, also for $P=1$ because $k\ge1$.

We have $S(N)=S(n)$, so $N\ge 3Y^2>Y$. Order the primes of $N$ increasingly and stop at the first product reaching $Y$, allowing the empty product when $Y=1$. For every earlier product $P<Y$ and next prime $p$,

$$
\frac1P\le |k-S(P)|\le\frac1{3Y^2}+\frac Kp.
$$

Since $P/(3Y^2)\le1/3$, we have $p\le2KP\le JP$. For every product $P$ up to and including the stopping product, the intervals $[w,Jw]$ with $w\mid P$ cover $[1,JP]$. Indeed at the next step a copy dilated by $p$ begins at $p\le JP$ and ends at $JPp$. The cover gives a divisor $W\mid N$ satisfying

$$
Y/J\le W\le Y.
$$

**Recovery without recording $k$.** Set $C=N/W$. Since $N$ is squarefree,

$$
|S(C)+S(W)-k|\le 1/(3Y^2).
$$

For two possible $W_1,W_2$ at the same $C$, allowing different integers $k_1,k_2$, we obtain

$$
\left|W_1 W_2\big(S(W_1)-S(W_2)-(k_1-k_2)\big)\right|
\le 2W_1 W_2/(3Y^2)\le 2/3.
$$

The expression inside the absolute value is an integer and hence zero. The two fractions differ by an integer and have reduced denominators $W_1,W_2$ respectively, including the case $W_i=1$. Thus $W_1=W_2$. Therefore the pair $(d,C)$ determines $n=dCW$.

**Counting.** Every such pair satisfies $dC=n/W\le JZ/Y$. Counting positive pairs with product at most $U$ gives the first bound in (1). Grouping $d$ in blocks $2^i\le d<2^{i+1}$ gives at most $U$ per block, proving the second. No factor counting possible values of $k$ is needed.

For real $X\ge2$ and $0<\delta\le1/3$, take $Z=\lfloor2X\rfloor$ and $Y=\lfloor(3\delta)^{-1/2}\rfloor\ge(3\delta)^{-1/2}/2$. Denoting the number of integers $1\le n\le2X$ with $|S(n)-k|\le\delta$ for some $k\ge1$ by $E(X,\delta)$, we obtain

$$
E(X,\delta)\ll X\sqrt\delta\,(\log X)^2.
$$

## 3. The integer zero and the constant

Take $\delta=A/\sqrt X$. For bounded $A$ and large $X$, the contribution from a positive nearest integer is $O_A(X^{3/4}(\log X)^2)$ by (1). When $A=0$ the count vanishes because the reduced denominator of $S(n)$ is $\operatorname{rad}(n)>1$.

If the nearest integer is zero and $n$ has at least three prime factors with multiplicity, its smallest prime factor is at most $n^{1/3}$. Then $\sqrt n S(n)\ge n^{1/6}$, exceeding the threshold for large $X$. There remain two cases.

* For $n=p^2$, the scaled distance is $1$. All prime squares in the interval contribute precisely when $A\ge1$. Their number is $\pi(\sqrt{2X})-\pi(\sqrt X)$, at most $\sqrt{2X}$.
* For $n=pq$, $p<q$ primes, the zero branch requires $\sqrt{q/p}+\sqrt{p/q}\le A$. This is impossible for $A\le2$. Equality at $2$ would require $p=q$, already treated using only one distinct prime.

For $A>2$ define

$$
\lambda=\left(\frac{A+\sqrt{A^2-4}}2\right)^2.
$$

The second case counts exactly the pairs with $q/p\le\lambda$ and $X<pq\le2X$. Indeed the inequality itself implies $S(n)<1/2$ for large $X$. In scaled coordinates $(s,t)=(p/\sqrt X,q/\sqrt X)$ the region is

$$
\mathcal R_A=\{(s,t):0<s<t,\quad 1<st\le2,\quad t/s\le\lambda\}.
$$

For fixed $A>2$ the region is bounded, stays away from the axes, and has boundary of area zero. The prime number theorem on fixed rectangles and approximation from inside and outside give a count asymptotic to $4X\,\operatorname{area}(\mathcal R_A)/(\log X)^2$. The factor four comes from $\log\sqrt X=(\log X)/2$. Under $u=st$, $v=t/s$ the area element is $du\,dv/(2v)$. Thus

$$
\operatorname{area}(\mathcal R_A)=\frac12\int_1^2du\int_1^\lambda\frac{dv}{v}=\tfrac12\log\lambda.
$$

The coefficient $2\log\lambda$ is $4\operatorname{arcosh}(A/2)$. This proves the claimed asymptotic.

## 4. A varying threshold

For $A=A(X)>2$ put $\lambda=((A+\sqrt{A^2-4})/2)^2$ and $L=\log X$. The same argument gives the more general formula

$$
C_A(X)\sim \frac X{L}\log\frac{L+\log\lambda}{L-\log\lambda}
\tag{2}
$$

whenever $A<X^{1/6}$ and $(A-2)\sqrt X/L^8\to\infty$. In particular, for any fixed $D>0$ and $2<A\le L^D$ subject to that lower-growth condition, the right hand side is asymptotic to $4\operatorname{arcosh}(A/2)X/L^2$. For $A=2+\epsilon(X)$ with $\epsilon(X)\to0$ and $\epsilon(X)\sqrt X/L^8\to\infty$, it is asymptotic to $4\sqrt{\epsilon(X)}\,X/L^2$.

**Proof.** Define $\pi_2(x;r)=\#\{p<q\le rp:\ pq\le x,\ p,q\text{ prime}\}$. Use [Saad Eddin and Suzuki, *On the distribution of products of two primes*, Theorem 4, p. 4](https://arxiv.org/pdf/1908.09503#page=4). For $1+x^{-5/12}<r\le x/4$, their unconditional estimate has the form

$$
\pi_2(x;r)=\frac{x}{\log x}
  \log\frac{\log x+\log r}{\log x-\log r}
  \left(1+O\!\left(\frac1{\log\log x}\right)\right).
$$

Here $\lambda<A^2<X^{1/3}$, and $\lambda-1\sim2\sqrt{A-2}$ as $A\downarrow2$. The assumed growth condition implies $\lambda>1+X^{-5/12}$ for large $X$. Apply the estimate at both $x=X$ and $x=2X$ with the **same** ratio $\lambda$. For $0<u=\log\lambda<L/3$ the derivative in $L$ of $\log((L+u)/(L-u))$ is $-2u/(L^2-u^2)$ and the function is at least $2u/L$. Replacing $L$ by $L+\log 2$ thus has relative cost $O(1/L)$. Subtraction yields (2) for the distinct-prime contribution.

Since $A<X^{1/6}$, products with at least three prime factors counted with multiplicity still cannot occur on the zero branch. The prime squares and the positive-integer contribution give a total error $O(\sqrt X+\sqrt A\,X^{3/4}L^2)$. When $2<A\le3$, the proposed main term is at least a constant times $\sqrt{A-2}\,X/L^2$, which dominates this error by the lower-growth condition. When $3<A<X^{1/6}$ the main term is at least a constant times $X/L^2$ and the error is $O(X^{5/6}L^2)$. This proves (2). The two special cases follow by expanding the logarithm for $\log\lambda=o(L)$ and using $\operatorname{arcosh}(1+\epsilon/2)\sim\sqrt\epsilon$.

## 5. Other powers and the Buchstab function

For every fixed $0<\theta<1/2$, one has

$$
\#\{X<n\le2X:\ n\text{ composite},\ \|S(n)\|\le n^{-\theta}\}
\sim
\left(\frac{\omega_{\mathrm B}(1/\theta)}{\theta}-1\right)\frac X{\log X}.
\tag{3}
$$

Here $\omega_{\mathrm B}(u)$ is Buchstab's function, defined by $u\omega_{\mathrm B}(u)=1$ for $1\le u\le2$ and $(u\omega_{\mathrm B}(u))'=\omega_{\mathrm B}(u-1)$ for $u>2$. The coefficient in (3) is positive. For $1/3\le\theta<1/2$ it equals $\log((1-\theta)/\theta)$ by integrating the differential equation on $2\le u\le3$.

By Section 2 the positive-integer branch contributes $O_\theta(X^{1-\theta/2}(\log X)^2)$, negligible against $X/\log X$. Let $P^-(n)$ be the least prime factor. On the zero branch $S(n)\le n^{-\theta}$ implies $P^-(n)\ge n^\theta>X^\theta$. Conversely, if $P^-(n)>(2X)^\theta/\theta$, the number of prime factors is at most $1/\theta$, since their product is at most $2X$. Hence $S(n)<(2X)^{-\theta}\le n^{-\theta}$.

Write $\Phi(x,y)=\#\{n\le x:P^-(n)>y\}$, setting $P^-(1)=\infty$. We use the uniform estimate recorded in [Kai Fan, *Numerically explicit estimates for the distribution of rough numbers*, J. Number Theory 260 (2024), p. 122, formula (1.3)](https://stvfan.github.io/files/papers/Numerically%20explicit%20estimates%20for%20the%20distribution%20of%20rough%20numbers.pdf#page=3) for $2\le y\le\sqrt x$,

$$
\Phi(x,y)=\frac{x}{\log y}
\left(\omega_{\mathrm B}\!\left(\frac{\log x}{\log y}\right)+O\!\left(\frac1{\log y}\right)\right).
$$

For either $y=X^\theta$ or $y=(2X)^\theta/\theta$, both $x=X$ and $x=2X$ are in the stated range for large $X$. Continuity of Buchstab's function gives

$$
\Phi(2X,y)-\Phi(X,y)\sim\frac{\omega_{\mathrm B}(1/\theta)}{\theta}\frac X{\log X}.
$$

Both bounds count all primes in $(X,2X]$. Subtracting their number by the prime number theorem proves (3).

## 6. An explicit finite consequence

Take an integer $X\ge64$, $0\le A\le2$, and put $L_2=1+\lfloor\log_2(2X)\rfloor$. The following estimate requires no auxiliary parameter.

$$
C_A(X)^4\le 5\,760\,000\,X^3 L_2^8.
\tag{4}
$$

Choose $Y=\lfloor(X/36)^{1/4}\rfloor$. Then $1\le Y$, $36Y^4\le X\le576Y^4$. The positive levels satisfy the hypothesis of (1), and the zero level contributes at most $\sqrt{2X}$. With $Z=2X$ and $J=2L_2$ we have $U<2^{2L_2}$ since $2L_2\le2^{L_2}$. It follows that $C_A(X)Y\le 2X+8XL_2^2\le10XL_2^2$. Taking fourth powers gives (4).

For $X=2^{160}$ take $Y=2^{38}$ directly in (1). Here $U=324\cdot 2^{123}$ and $1+\lfloor\log_2 U\rfloor=132$. In particular

$$
3\,000\,000\, C_2(2^{160})<2^{160}.
\tag{5}
$$

Lean checks (4) and (5) using integer arithmetic and the rational parameter $a=A^2$. The case $a=4$ bounds every real $A$ in $[0,2]$ by monotonicity. This is a count over the entire interval obtained from inequalities. It does not require enumerating its elements.

## Scope

The result concerns composite integers. If primes were included they would contribute order $X/\log X$ for every fixed positive threshold. No asymptotic is claimed for the positive-integer branch on its own, or for all $A\le2$. The proof does not use a hypothesis on zeta zeros or the translated graph argument of the signed Giuga study. The prime-counting and asymptotic steps are paper arguments. The [appendix](Sharper.md) refines the error estimate using a different choice of divisor. OpenAI Codex assisted with the mathematical derivation and drafting. No priority claim is made.
