# Exact peak heights for decreasing prime weights

Research draft · 30 December 2026

## 1. Classification

Let $a_p>0$ be strictly decreasing as $p$ runs through the primes. For a finite set $E$ of primes write
$$
 a(E)=\sum_{p\in E}a_p,\qquad
 h(E)=\prod_{p\in E}\frac1{p-1}.
$$
The empty set has sum zero and weight one. For a real $s$ and an integer $q\ge2$ define
$$
 w_q(s)=\sum_{\substack{E\ \mathrm{finite},\ a(E)=s\\
                         p\ge q\ \mathrm{for\ all}\ p\in E}}h(E).
$$
Each sum is initially interpreted as a nonnegative series. In particular $w_q(0)=1$ and $w_q(s)=0$ for $s<0$.

**Theorem.** For every such sequence,
$$
 w_2(0)=1,\qquad w_2(a_2)=1+w_3(a_2),\qquad
 w_2(t)\le\frac{79}{80}\quad(t\notin\{0,a_2\}).
 \tag{1}
$$
Consequently $\sup_t w_2(t)=1+w_3(a_2)$. The maximizing points are precisely $0,a_2$ if $w_3(a_2)=0$, and just $a_2$ otherwise. These conclusions concern finite sums and their weights. They require no convergence assumption on a random series.

For $a_p=p^{-k}$, $k>0$, the weight $h(E)$ is $1/\varphi(d)$ for the squarefree product $d=\prod_{p\in E}p$. Thus $w_2(s)$ is the coefficient $A(s)$ in [Concentration for real exponents and coincident finite sums](RealExponents.md). For **every real $k>0$** the leading coefficient there is determined by
$$
 \boxed{\displaystyle
 m(k)=1+
 \sum_{\substack{E\ \mathrm{finite\ set\ of\ odd\ primes}\\
                  \sum_{p\in E}(2/p)^k=1}}
 \prod_{p\in E}\frac1{p-1}.}
 \tag{2}
$$
In particular $m(k)>1$ holds exactly when some finite sum of the reciprocals $p^{-k}$ over distinct odd primes equals $2^{-k}$. Coincidences confined to other levels do not change the maximum.

## 2. Counting representations by their least prime

Fix a finite cutoff $y\ge3$. For an odd integer $q\ge3$ and an integer $j\ge1$ let
$$
 M_j(q)=\max_{s\in\mathbb R}
 \sum_{\substack{E\subseteq\{p:q\le p\le y\}\\
                 a(E)=s,\ |E|\ge j}} h(E).
$$
The dependence on $y$ is suppressed. Each maximum exists by finiteness, and $M_j(q)=0$ for $q>y$. Since a sum has at most one singleton representation,
$$
 M_1(q)\le\frac1{q-1}+M_2(q).
 \tag{3}
$$
If a representation of size at least $j+1$ has least prime $p$, the remaining primes are all at least $p+2$, and their sum is prescribed once $p$ and the original sum are fixed. Removing $p$ therefore gives
$$
 M_{j+1}(q)\le
 \sum_{\substack{q\le p\le y\\p\ \mathrm{prime}}}\frac{M_j(p+2)}{p-1}
 \qquad(j\ge1).
 \tag{4}
$$
The argument only uses odd integer cutoffs. In particular $p+2$ need not be prime.

We claim that
$$
 M_1(q)\le\frac2{q-1},\qquad M_2(q)\le\frac1{q-1},
 \qquad M_3(q)\le\frac1{2(q-1)}.
 \tag{5}
$$
Proceed downwards in odd $q$. Assuming the first bound for all larger odd cutoffs, (4) with $j=1$ gives
$$
 M_2(q)\le\sum_{\substack{p\ge q\\p\ \mathrm{prime}}}\frac2{(p-1)(p+1)}
 \le\sum_{\substack{n\ge q\\n\ \mathrm{odd}}}
 \left(\frac1{n-1}-\frac1{n+1}\right)
 =\frac1{q-1}.
$$
Now (3) gives the first bound at $q$, establishing the first two bounds by induction. Substituting the second into (4) with $j=2$ gives the third by the same telescoping sum, with half the weight.

At $q=3$ the odd integer nine is absent from the prime sums, so
$$
 M_2(3)\le \frac12-\frac2{8\cdot10}=\frac{19}{40},
 \qquad
 M_3(3)\le \frac14-\frac1{8\cdot10}=\frac{19}{80}.
 \tag{6}
$$
All bounds are independent of $y$. For each fixed sum the corresponding weights increase to the unrestricted weights as $y\to\infty$, since every finite representation eventually appears. Thus (5) and (6) also bound the total weight at any prescribed level with the indicated minimum cardinality, even when there are infinitely many representations.

## 3. Odd primes and the possible singleton

Consider $s>0$. If $s$ has no singleton representation by an odd prime, (6) gives $w_3(s)\le19/40$. If $s=a_{p_0}$ for an odd prime $p_0$, a representation with at least two terms can use only primes strictly larger than $p_0$. Indeed, any prime at most $p_0$ would contribute at least $s$ by itself. Applying the $M_2$ bound in (5) at $q=p_0+2$ gives
$$
 w_3(s)\le\frac1{p_0-1}+\frac1{p_0+1}.
$$
This is at most $3/4$ for $p_0=3$ and at most $5/12<19/40$ for $p_0\ge5$. We have proved
$$
 w_3(a_3)\le\frac34,\qquad
 w_3(s)\le\frac{19}{40}\quad (s>0,\ s\ne a_3).
 \tag{7}
$$

## 4. Adjoining the prime two

Put $a=a_2$. Since the weight attached to two is one,
$$
 w_2(t)=w_3(t)+w_3(t-a).
 \tag{8}
$$
At $t=0$ and $t=a$ this gives the asserted equalities. For $t<0$ the weight is zero. For $0<t<a$, (7) gives $w_2(t)=w_3(t)\le3/4$.

Suppose $t>a$. No singleton odd prime has value $t$. If $t-a\ne a_3$, both terms of (8) are bounded by $19/40$, giving a total at most $19/20$.

The remaining case is $t=a_2+a_3$. Any two distinct odd primes contribute at most $a_3+a_5<a_2+a_3$, so every representation of $t$ by odd primes has at least three members. By (6) and (7),
$$
 w_2(t)\le\frac{19}{80}+\frac34=\frac{79}{80}.
$$
This proves (1) and hence (2).

## 5. A uniform bound for truncating the height formula

Let $y\ge2$, let $q$ be the least odd integer strictly greater than $y$, and set $P_y=\prod_{p\le y}(1-1/p)$. Define $m_y(k)$ by retaining only subsets of primes at most $y$ in (2). Then
$$
 0\le m(k)-m_y(k)\le\frac1{(q-1)P_y}\qquad(k>0).
 \tag{9}
$$
Indeed every omitted representation has an odd prime prefix contained in $[3,y]$ and a nonempty remainder using primes $\ge q$. For each prefix the prescribed remainder has weight at most $2/(q-1)$ by (5). The sum of weights over all possible prefixes, including the empty one, is
$$
 \prod_{3\le p\le y}\left(1+\frac1{p-1}\right)=\frac1{2P_y}.
$$
Multiplication gives (9). In particular the bound is $O((\log y)/y)$ by Mertens' product theorem, independently of the exponent.

**Example.** For the unique $\kappa\in(1,2)$ satisfying $(2/3)^\kappa+(2/5)^\kappa=1$, the set $\{3,5\}$ contributes $1/8$ in (2). Thus $m(\kappa)\ge9/8$ and the unique maximizing point is $2^{-\kappa}$. Formula (2) retains every further representation, should one exist.

The [Lean bounds](../proofs/OddWeights.lean) treat finite families. The passage to the limiting distribution and the claims about real exponents require separate review. OpenAI Codex assisted with the derivation and writing. No priority claim is made.
