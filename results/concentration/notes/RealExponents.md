# Concentration for real exponents and coincident finite sums

Yulin Liu · Research draft · 30 December 2026

## The statement

Fix a real $k>0$. Let $(B_p)_p$ be independent Bernoulli variables indexed by primes with $\Pr(B_p=1)=1/p$, and write
$$
 Z=\sum_p B_p p^{-k},\qquad S_k(n)=\sum_{p\mid n} p^{-k},
 \qquad Q(\varepsilon)=\sup_{t\in\mathbb R}\Pr(Z\in[t,t+\varepsilon]).
$$
The series converges almost surely since its expectation is finite. The law of $Z$ is the limiting law of $S_k$ on the integers. Indeed, finite truncations converge in distribution by the Chinese remainder theorem, and in both models the mean tail above $y$ is bounded by $\sum_{p>y}p^{-k-1}$.

For $s\in\mathbb R$ define
$$
 A(s)=\sum_{\substack{d\ge 1\ {\rm squarefree}\\ S_k(d)=s}}\frac{1}{\varphi(d)},
 \qquad m=\sup_s A(s),\qquad \mathcal P=\{s:A(s)=m\}.
$$
Here $S_k(1)=0$ and $\varphi(1)=1$. Each distinct squarefree representative contributes its full weight, including when several representatives yield the same value.

**Theorem.** The constant $m$ is finite, $m\ge1$, and $\{s:A(s)\ge h\}$ is finite for every $h>0$. In particular $\mathcal P$ is finite and nonempty. As $\varepsilon\downarrow0$,
$$
 Q(\varepsilon)\sim \frac{k e^{-\gamma}m}{\log(1/\varepsilon)}.
 \tag{1}
$$
For every fixed real $s$,
$$
 \frac{\log(1/\varepsilon)}{k e^{-\gamma}}
 \Pr(s\le Z\le s+\varepsilon)\longrightarrow A(s),\qquad
 \log(1/\varepsilon)\Pr(s-\varepsilon\le Z\le s)\longrightarrow 0.
 \tag{2}
$$
Set $m_2=\sup_{s\notin\mathcal P}A(s)<m$. For every fixed $\eta>0$,
$$
 \limsup_{\varepsilon\downarrow0}
 \ \sup_{\substack{I=[t,t+\varepsilon]\\
                 \operatorname{dist}(I,\mathcal P)\ge\eta\varepsilon}}
 \frac{\log(1/\varepsilon)}{k e^{-\gamma}}\Pr(Z\in I)\le m_2 .
 \tag{3}
$$
Consequently every sequence of intervals of length $\varepsilon$ with mass $(1-o(1))Q(\varepsilon)$ has distance $o(\varepsilon)$ from the finite set $\mathcal P$. The distance is that of the whole interval to the set. This conclusion allows the interval to extend to the left of a peak.

If all finite sums for distinct squarefree $d$ are distinct, then $m=1$, $\mathcal P=\{0,2^{-k}\}$ and $m_2=1/2$. The theorem permits coincidences for exceptional real exponents.

## 1. Removing one selected prime

Write $\lambda=\varepsilon^{-1/k}$, $L=\log\lambda$ and
$$
 M_y=\prod_{p\le y}(1-1/p),\quad
 R_y=\sum_{p>y} B_p p^{-k},\quad q(y)=\sup_{|I|=\varepsilon}\Pr(R_y\in I).
$$
Throughout, intervals are closed. We use Mertens' product theorem $M_y\sim e^{-\gamma}/\log y$, Chebyshev's bound $\pi(y)\ll y/\log y$, and
$$
 \mathbb E R_y\ll_k y^{-k}/\log y\quad(y\ge 2)
 \tag{4}
$$
by dyadic summation. Constants in estimates may depend on $k$. Since the primes up to $y$ are all absent with probability $M_y$, independently of $R_y$,
$$
 q(y)\le Q(\varepsilon)/M_y.
 \tag{5}
$$

For any sum $X$ of a deterministic subset of the independent terms containing the term indexed by $p$, and any Borel set $J$,
$$
 \Pr(B_p=1,\ X\in J)
 =\frac1{p-1}\Pr(B_p=0,\ X+p^{-k}\in J).
 \tag{6}
$$
This follows by conditioning on all other coordinates. In particular, for $h>0$ and $|J|=\varepsilon$,
$$
 \Pr(R_y\in J,\ R_y\ge h)
 \le \frac{\mathbb E[R_y\,{\bf1}_{R_y\in J}]}{h}
 \le \frac{q(y)}{h}\sum_{p>y}\frac{p^{-k}}{p-1}
 \ll_k \frac{y^{-k}q(y)}{h}.
 \tag{7}
$$
For the second inequality expand the expectation, use (6), then drop the condition $B_p=0$ on the right. Each remaining translated interval has length $\varepsilon$. All summands are nonnegative.

## 2. A uniform bound for selections between two cutoffs

Choose a fixed real $B>2$ so large that $Bk>2(k+1)+1$, and set $z=\lambda^{1/B}$. We claim that for all sufficiently large $a\ge2$, all $z>a$, and all sufficiently small $\varepsilon$,
$$
 \Pr(Z\in I,\ \exists p\in(a,z]\colon B_p=1)
 \le C_k\frac{\log a}{a}Q(\varepsilon)
 \quad(|I|=\varepsilon).
 \tag{8}
$$
The constant is independent of $a,I,\varepsilon$.

Partition $(a,z]$ into blocks $(u,\min(u^2,z)]$ with $u=a^{2^j}<z$. For one such block let $v=u^B$. Applying the union bound and (6) to the full sum $Z$, then dropping each requirement $B_p=0$, bounds the contribution by
$$
 \sum_{u<p\le\min(u^2,z)}\frac{1}{p-1}\Pr(Z\in I-p^{-k}).
 \tag{9}
$$
Now condition on the **same** coordinates $B_r$ for all $r\le v$ in every term of (9). Their sum $T=Z-R_v$ is fixed under this conditioning. The remaining variable $R_v$ is independent of those coordinates and has its original distribution. Its candidate intervals $I-T-p^{-k}$ have left endpoints separated by at least
$$
 \Delta=k u^{-2(k+1)}
$$
by the mean value theorem. Since $u<z$ and $Bk>2(k+1)$, we have $\varepsilon<\Delta/3$ uniformly for sufficiently large $\lambda$. At most one candidate interval meets $[0,\Delta/3]$. Its weight times its probability is at most $2q(v)/u$. Every other candidate either misses $[0,\infty)$ or requires $R_v\ge\Delta/3$. By (7) each such probability is $O_k(v^{-k}q(v)/\Delta)$. The weights in the block sum to $O(1)$ by Chebyshev's bound and partial summation. Our choice of $B$ gives $v^{-k}/\Delta\ll_k u^{-1}$. Thus (9) is
$$
 \ll_k q(v)/u\ll_k Q(\varepsilon)(\log u)/u
$$
by (5) and Mertens' theorem. Summation uses $\sum_{j\ge0}2^j a^{-2^j}\ll1/a$ for $a\ge 2$, proving (8). No independence between a selected prime and its containing sum was used.

## 3. Isolation of a finite sum

Let $A_a(s)$ be the sum defining $A(s)$ restricted to $d\mid\prod_{p\le a}p$, and put $m_a=\max_s A_a(s)$. The distribution of $Z-R_a$ assigns mass $M_a A_a(s)$ to $s$, by multiplication of the Bernoulli probabilities.

First, for every interval $J$ of length $\varepsilon$,
$$
 \Pr(R_z\in J,\ \exists p\in(z,\lambda]\colon B_p=1)\ll_k 1/L.
 \tag{10}
$$
Indeed (6) and the union bound majorize this probability by the expectation of
$$
 \sum_{\substack{z<p\le\lambda\\ p^{-k}\in J-R_z}}\frac1{p-1}.
$$
For any realization, the candidate values $p^{-k}$ are at least $\varepsilon$ and lie in an interval of length $\varepsilon$. The ratio of the largest to the smallest is at most two. All candidate primes therefore lie in $[P,2^{1/k}P]$ for some $P\ge z$, if any exist. Chebyshev's bound gives $O_k(1/\log z)=O_k(1/L)$.

Fix $a$ and take $\lambda$ sufficiently large in terms of $a,k$. When all primes in $(a,z]$ are absent, the two sums $Z-R_a$ and $R_z$ retain their independent laws. Put $\rho=z^{-k/2}$. By (4) the probability that $R_z>\rho$ is $O_k(z^{-k/2})=o(M_\lambda)$. For $I=[t,t+\varepsilon]$ at most one support point $s$ of $A_a$ lies in $[t-\rho,t+\varepsilon]$, since the support is finite and $\rho+\varepsilon\to0$. This choice is made before sampling the tail.

Write $c_a=C_k(\log a)/a$ as in (8). Outside the event of (8) and the discarded large tail, the only possible prefix value is this $s$. The contribution of its configurations with a selection in $(z,\lambda]$ is at most
$$
 M_a A_a(s)\frac{M_z}{M_a}\, O_k(1/L)=o_a(M_\lambda)
$$
by (10). The configurations with no selection in $(a,\lambda]$ have independent tail $R_\lambda$. Hence uniformly in $I$,
$$
 \Pr(Z\in I)\le c_a Q(\varepsilon)
 + M_\lambda A_a(s)\Pr(R_\lambda\in I-s)+o_a(M_\lambda).
 \tag{11}
$$
The middle term is zero when no candidate exists. For fixed $a$ the remainder divided by $M_\lambda$ tends to zero independently of $I$.

Conversely, for each $s$, imposing the prefix value $s$, absence throughout $(a,\lambda]$, and $R_\lambda\le\varepsilon$ gives
$$
 \Pr(Z\in[s,s+\varepsilon])\ge M_\lambda A_a(s)(1-O_k(1/L))
 \tag{12}
$$
by (4) and Markov's inequality.

## 4. Passage to the limit and location of peaks

Taking the supremum in (11) for a fixed $a$ with $c_a<1/2$ yields $\limsup Q(\varepsilon)/M_\lambda\le m_a/(1-c_a)<\infty$. By (12), every $m_b$ for fixed $b$ is bounded by this same limit superior. Since $A_b(s)\uparrow A(s)$, the increasing limit of $m_b$ equals $\sup_s A(s)=m<\infty$. We have $A(0)=1$. Applying (11) and (12) again, then letting $a$ tend to infinity, proves $Q(\varepsilon)/M_\lambda\to m$, hence (1).

For fixed $t$ and $a$, the candidate for either adjacent interval in (11) eventually equals $t$ if $A_a(t)>0$ and is absent otherwise. For the left interval $R_\lambda$ would have to vanish. This has probability zero by divergence of the reciprocal prime sum. For the right interval (11) and (12) give
$$
 A_a(t)\le\liminf_{\varepsilon\downarrow0}
 \frac{\Pr(Z\in[t,t+\varepsilon])}{M_\lambda}
 \le\limsup_{\varepsilon\downarrow0}
 \frac{\Pr(Z\in[t,t+\varepsilon])}{M_\lambda}
 \le A_a(t)+c_a m .
$$
Letting $a\to\infty$ proves (2) on both sides. The resulting bound $0\le A(t)-A_a(t)\le c_a m$ holds for every $t$. Thus each positive superlevel set is contained in a finite prefix support. In particular the maximum is attained, and the gap $m-m_2$ is strictly positive.

Finally, if $I$ is as in (3) and its candidate belongs to $\mathcal P$, then $\Pr(R_\lambda\in I-s)\le\Pr(R_\lambda\ge\eta\varepsilon)\ll_k 1/(\eta L)$ by (4). For any other candidate $A_a(s)\le A(s)\le m_2$. Taking the supremum in (11), passing to the limit superior, and letting $a\to\infty$ proves (3).

## 5. Examples and scope

For positive integral $k$, multiplying $S_k(d)$ by $d^k$ shows that the reduced denominator is exactly $d^k$ for squarefree $d$. Indeed, modulo each prime $p\mid d$ only the summand $(d/p)^k$ survives. Thus the finite sums are distinct. More generally, for each pair of distinct squarefree integers their difference of sums is a nonzero real analytic function of $k$ on $(0,\infty)$, as seen from the smallest prime in the symmetric difference when $k\to\infty$. Its zeros are isolated. A countable union over pairs shows that distinctness holds except at most countably many real exponents. In the distinct case the weights are $1/\varphi(d)$, equal to one just for $d=1,2$ and otherwise at most $1/2$, with equality for $d=3,6$.

There is a genuine exception. The continuous strictly decreasing function $(2/3)^k+(2/5)^k$ exceeds one at $k=1$ and is below one at $k=2$. At its unique crossing $\kappa\in(1,2)$,
$$
 S_\kappa(2)=2^{-\kappa}=3^{-\kappa}+5^{-\kappa}=S_\kappa(15).
$$
Consequently $m\ge 1+1/\varphi(15)=9/8$. This is a lower bound, since further coincidences have not been excluded.

## 6. Dependence of the leading coefficient on the exponent

We now write $m(k)$ and $m_a(k)$ to indicate the exponent.

**Corollary.** On every compact interval $K\subset(0,\infty)$ and for every $h>0$, only finitely many $k\in K$ satisfy $m(k)\ge1+h$. The set of discontinuities of $m(k)$ equals $\{k:m(k)>1\}$. It is countable and is dense in $(0,1]$.

**Proof.** The constant in (8) can be chosen uniformly on $K=[k_0,k_1]$. Indeed, choose $B$ so that $Bk_0>2(k_1+1)+1$, use $\Delta\ge k_0 u^{-2(k_1+1)}$, and bound the sum in (7) by $O_K(v^{-k})$. All other constants used for (8) are absolute or depend only on $K$ and this choice of $B$. Thus $c_a=C_K(\log a)/a$ works for every $k\in K$. The threshold in (11) can still depend on the finite sums at that particular $k$, since we take the limit separately at each exponent. By (11) and (12),
$$
  m_a(k)\le m(k)\le \frac{m_a(k)}{1-c_a}
 \quad (k\in K,\ c_a<1).
$$
Choose $a$ so large that $1/(1-c_a)<1+h$. Then $m(k)\ge1+h$ requires a coincidence among subsets of primes up to $a$, since distinct sums would give $m_a(k)=1$. There are only finitely many pairs to consider and each analytic difference has finitely many zeros on $K$. This proves the finiteness assertion. In particular $m(k')\to1$ as $k'\to k$ with $k'\ne k$, at every $k>0$, giving the description of the discontinuities and countability.

To prove density, fix $0<r\le1$ and $P>2$. In increasing order, take primes $p>P$ until the sum of $(2/p)^r$ first strictly exceeds one. This finite set $E$ exists by divergence of the reciprocal prime sum. Put $H(k)=\sum_{p\in E}(2/p)^k$. We have
$$
 1<H(r)\le 1+(2/P)^r,\qquad
 H(r+d)\le(2/P)^d H(r)\quad(d>0).
$$
The unique solution $\kappa$ of $H(\kappa)=1$ therefore satisfies
$$
 0<\kappa-r\le\frac{\log(1+(2/P)^r)}{\log(P/2)}\longrightarrow0
 \quad (P\to\infty).
$$
At this exponent the product $d_E$ of the primes in $E$ gives the same sum as $2$, whence $m(\kappa)\ge1+1/\varphi(d_E)>1$. Taking $r<1$ in any prescribed open subinterval and $P$ sufficiently large proves density there. The construction with $r=1$ also provides discontinuities approaching one from above. $\square$

## 7. Context

The order of magnitude follows already from [Erdős and Kátai, Theorem 1](https://acta.bibl.u-szeged.hu/14725/1/math_041_fasc_003_004_295-305.pdf#page=3), as restated in [Koukoulopoulos, Theorem 1.1](https://dms.umontreal.ca/~koukoulo/documents/publications/addfncs.pdf#page=2). The weighted sum over a level set has a close precedent in [Toulmonde, Theorems 1 and 2](https://www.impan.pl/shop/en/publication/transaction/download/product/83896#page=4) for the relative modulus of the distribution of $\varphi(n)/n$. In additive coordinates the latter has weights $-\log(1-1/p)$. The argument above treats the weights $p^{-k}$ directly, without a quantitative spacing assumption on distinct finite sums.

The asymptotic proof is for independent review. The [complete draft](../paper/Concentration.pdf) further identifies the exact coefficient and the entire interval of density. OpenAI Codex assisted with the derivation, literature search and drafting. No priority claim is made.
