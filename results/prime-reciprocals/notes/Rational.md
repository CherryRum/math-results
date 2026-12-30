# Reciprocal sums of prime divisors in shrinking intervals about a rational number

**Yulin Liu** · 30 December 2026 · Research draft for independent review

## 1. A dichotomy for fixed rational centres

Let $S(n)=\sum_{p\mid n}1/p$ with one term per distinct prime divisor and $S(1)=0$. Fix a rational number $a/b\ge0$ in lowest terms with $b\ge1$, an exponent $0<\theta<1$ and a constant $c>0$. Count **all** positive integers in the dyadic interval by

$$
D_{a/b}(X;\theta,c)=\#\{X<n\le2X:\ |S(n)-a/b|\le c n^{-\theta}\}.
$$

Let $\omega_{\rm B}$ be Buchstab's continuous function on $[1,\infty)$, defined by $u\omega_{\rm B}(u)=1$ on $1\le u\le2$ and $(u\omega_{\rm B}(u))'=\omega_{\rm B}(u-1)$ for $u>2$. Put $B_\theta=\omega_{\rm B}(1/\theta)/\theta$ and $L=\log X$. Write $\varphi$ for Euler's totient, with $\varphi(1)=1$.

**Theorem.** If $b$ is squarefree and $a/b=S(b)$, then

$$
D_{a/b}(X;\theta,c)=
\frac{B_\theta}{\varphi(b)}\,\frac X L
 +O_{b,\theta,c}\left(\frac X{L^2}\right).
\tag{R.1}
$$

For every other reduced rational centre,

$$
D_{a/b}(X;\theta,c)\ll_{b,\theta,c}X^{1-\theta/2}L^2.
\tag{R.2}
$$

In particular the limit of $D_{a/b}(X;\theta,c)L/X$ is positive exactly at the rational values actually attained by $S$. Its value there is independent of the fixed radius multiplier $c$. This is a statement at a fixed centre. It does not assert uniformity when the denominator or $\theta$ varies with $X$.

The background includes work on concentration functions of additive functions, for example [Koukoulopoulos, *On the concentration of certain additive functions*](https://dms.umontreal.ca/~koukoulo/documents/publications/addfncs.pdf). Here the centre is prescribed, the radius depends on $n$, and the count is over a finite interval growing with $X$. The analytic inputs are the standard prime number theorem with error $O(x/\log^2x)$ and a uniform estimate for rough integers stated in Section 4.

## 2. The contribution with no exact divisor

For squarefree $P>1$, the numerator $P S(P)=\sum_{p\mid P}P/p$ is nonzero modulo every prime dividing $P$. Thus the reduced denominator of $S(P)$ is $P$, also true at $P=1$. For arbitrary $n$ it follows that the reduced denominator of $S(n)$ is $N=\operatorname{rad}(n)$, the product of its distinct prime divisors. Hence

$$
S(n)=a/b\quad\Longleftrightarrow\quad N=b\ \text{and}\ S(b)=a/b.
$$

We first count the integers for which **no** squarefree divisor $P\mid n$ satisfies $S(P)=a/b$. If the condition in (R.1) fails, this covers every integer. If it holds, this covers exactly the integers with $b\nmid n$.

Let $\delta=c X^{-\theta}$ and $y=1/(2\sqrt\delta)$. We can suppose $X$ is large enough that $y>1$ and $b\delta y<1/2$. For every integer under consideration and every squarefree divisor $P\mid n$,

$$
|a/b-S(P)|\ge\frac1{bP},
$$

since the difference is nonzero and becomes integral upon multiplication by $bP$. In particular $N\ge 1/(b\delta)>y$.

Order the $K$ distinct prime factors of $n$ increasingly and multiply them until the product reaches or exceeds $y$. At an earlier prefix product $P<y$, starting with $P=1$, let $p$ be the next prime. All remaining primes are at least $p$, so

$$
\frac1{bP}\le |a/b-S(P)|\le \delta+\frac Kp,
\qquad p\le 2bKP.
$$

Write $J=2bK$. For each product $P$ through the stopping product, the intervals $[w,Jw]$, $w\mid P$, cover $[1,JP]$. The assertion begins at $P=1$. Adjoining $p$ adds the same cover dilated by $p$, which starts at $p\le JP$ and ends at $JPp$. Consequently one may choose a divisor $W$ of $N$ with $y/J\le W\le y$.

Write $N=CW$ and $n=dN$. At fixed $C$ one must have

$$
|S(W)-(a/b-S(C))|\le\delta,
$$

because $C$ and $W$ are coprime. If two distinct choices $W_1,W_2$ occurred, their reduced denominators would differ, forcing

$$
2\delta\ge |S(W_1)-S(W_2)|\ge 1/(W_1W_2)\ge4\delta,
$$

a contradiction. Thus the pair $(d,C)$ determines $n$ and satisfies

$$
dC=n/W\le 2XJ/y\le 8 b X\sqrt{\delta}\,\frac{\log(2X)}{\log 2}.
$$

The number of positive pairs with product at most $U\ge1$ is at most $U(1+\log U)$ by the harmonic sum, and is zero for $U<1$. This proves (R.2) for the contribution in this section. For fixed positive $\theta$ it is also $O_{b,\theta,c}(X/L^2)$.

## 3. Isolating all powers supported on the denominator

Suppose now that $b$ is squarefree and $a/b=S(b)$. For each $n$ divisible by $b$ write

$$
T=\prod_{p\mid b}p^{v_p(n)},\qquad n=Tm.
$$

Then $\operatorname{rad}(T)=b$, $(m,b)=1$, and $S(n)-a/b=S(m)\ge0$. Conversely each such pair $T,m$ gives a unique $n$ with this decomposition. At $b=1$ one has $T=1$.

The set $\mathcal T_b=\{T\ge1:\operatorname{rad}(T)=b\}$ satisfies

$$
\sum_{T\in\mathcal T_b}\frac1T=\prod_{p\mid b}\frac1{p-1}=\frac1{\varphi(b)},
\qquad
\sum_{T\in\mathcal T_b}\frac1{\sqrt T}=\prod_{p\mid b}\frac1{\sqrt p-1}<\infty.
\tag{R.3}
$$

Both identities follow by summing the geometric series over the positive exponents. They include empty products. For $T>L^4$ the number of possible pairs is at most

$$
2X\sum_{\substack{T\in\mathcal T_b\\ T>L^4}}\frac1T
\le \frac{2X}{L^2}\sum_{T\in\mathcal T_b}\frac1{\sqrt T}
\ll_b X/L^2.
$$

Also $\sum_{T\in\mathcal T_b}(1+\log T)/T<\infty$ by (R.3). It therefore suffices to treat $T\le L^4$, where $X/T<m\le2X/T$ implies $m>1$ for large $X$.

## 4. Small exponents

Let $0<\theta<1/2$ and write $P^-(m)$ for the least prime divisor, with $P^-(1)=\infty$. For $X<Tm\le2X$ put

$$
y_-=\frac{X^\theta}{c},\qquad y_+=\frac{(2X)^\theta}{c\theta}.
$$

If $S(m)\le c(Tm)^{-\theta}$, then $P^-(m)\ge (Tm)^\theta/c>y_-$. Conversely if $P^-(m)>y_+$, then for large $X$ the number of distinct prime factors is at most $1/\theta$. Indeed, putting $h=\lfloor 1/\theta\rfloor+1$, the inequality $y_+^h>2X$ holds eventually since $\theta h>1$. We obtain $S(m)\le 1/(\theta y_+)=c(2X)^{-\theta}$. Both cutoffs eventually exceed every prime dividing $b$, so the coprimality condition is automatic in both bounding counts.

Write $\Phi(x,y)=\#\{m\le x:P^-(m)>y\}$. The uniform estimate recorded in [Kai Fan, *Numerically explicit estimates for the distribution of rough numbers*, J. Number Theory 260 (2024), p. 122, formula (1.3)](https://stvfan.github.io/files/papers/Numerically%20explicit%20estimates%20for%20the%20distribution%20of%20rough%20numbers.pdf#page=3) gives for $2\le y\le\sqrt x$,

$$
\Phi(x,y)=\frac{x}{\log y}\left(\omega_{\rm B}
  \left(\frac{\log x}{\log y}\right)+O\left(\frac1{\log y}\right)\right).
$$

For $y=y_\pm$ and $x=X/T,2X/T$ this range holds uniformly because $T\le L^4$ and $\theta<1/2$. In both cases $\log y=\theta L+O_{\theta,c}(1)$ and

$$
\frac{\log x}{\log y}=\frac1\theta+
 O_{\theta,c}\left(\frac{1+\log T}L\right).
$$

Buchstab's function is Lipschitz on a compact neighbourhood of $1/\theta>2$ by its differential equation and continuity. Thus either cutoff gives

$$
\Phi(2X/T,y)-\Phi(X/T,y)=
 B_\theta\frac X{TL}
 +O_{\theta,c}\left(\frac{X(1+\log T)}{TL^2}\right).
\tag{R.4}
$$

The same formula follows for the count at fixed $T$ by squeezing.

## 5. The boundary and larger exponents

Let $1/2\le\theta<1$. Now $B_\theta=1$. For each $T\le L^4$, every prime $m\in(X/T,2X/T]$ is coprime to $b$ and satisfies $1/m\le c(Tm)^{-\theta}$ for sufficiently large $X$, uniformly in $T$, since $L^4/X=o(X^{-\theta})$. The [prime number theorem with remainder](https://arxiv.org/pdf/2206.12557#page=1) implies $\pi(x)=x/\log x+O(x/\log^2x)$, so the prime contribution equals the right hand side of (R.4) with $B_\theta=1$.

If $m$ is composite, let $p=P^-(m)$. The condition requires

$$
m\ge p^2\ge (Tm)^{2\theta}/c^2.
$$

For $\theta>1/2$ this is impossible once $X^{2\theta-1}>c^2$, since $m\le Tm$. For $\theta=1/2$ it forces $T\le c^2$.

At the original radius $c=1$ the boundary forces $T=1$ and $m=p^2$. Hence only the centre zero can have such contributions, amounting to at most $\sqrt{2X}$ integers. For arbitrary fixed $c>0$ and $\theta=1/2$, all prime factors of $m$ are greater than $\sqrt X/c$, so $m$ has at most two with multiplicity for large $X$. Each factor of a composite $m$ is then at most $2c\sqrt X$ since the other factor exceeds $\sqrt X/c$. The number of such pairs over the bounded choices of $T$ is $O_c(\pi(2c\sqrt X)^2)=O_c(X/L^2)$.

Summing (R.4) or its prime version over $T\le L^4$ and applying (R.3) now yields (R.1). The tail in the main coefficient is $O_b(L^{-2})$. The errors just bounded and the contribution of Section 2 fit inside the stated remainder.

## 6. Examples and scope

* The centres $0=S(1)$ and $1/2=S(2)$ have the same main coefficient $B_\theta$. For $1/2$, the powers $T=2^j$, $j\ge1$, have total weight $\sum_{j\ge1}2^{-j}=1$. Counting only the single choice $T=2$ would miss half the main term.
* The centre $5/6=S(6)$ has coefficient $B_\theta/2$. In contrast $1/6$ has the same denominator and falls under (R.2). So does $1/4$, whose denominator is not squarefree.
* At $1$ the estimate (R.2) applies because $S(1)=0$. This concerns approximation to a positive integer, one component of the nearest-integer problem in [the threshold note](Threshold.md).
* The centre $1/2$ illustrates the one-sided nature of the main term. For every centre in (R.1), all observations strictly below it come from Section 2, with the bound (R.2). The full main term is retained on the upper side including equality. Even if equality is removed the same main term remains, since $S(n)=a/b$ forces $\operatorname{rad}(n)=b$ and (R.3) bounds their number up to $2X$ by $O_b(\sqrt X)$.

The finite divisor argument uses the same idea as the positive-integer estimate, with a denominator-dependent separation. The rough-number estimate and the prime number theorem are external inputs. The [Lean bound](../proofs/RationalWindow.lean) and [support criterion](../proofs/RationalTarget.lean) verify the finite reductions. The asymptotic formula is a paper argument. See also [the moving-centre extension](../paper/LocalCounts.pdf). OpenAI Codex assisted with the derivation and writing. No claim of priority is made.
