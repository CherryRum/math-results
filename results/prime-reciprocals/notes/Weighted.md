# A weighted divisor cover for a family of reciprocal congruences

Research note for verification · 30 December 2026

This is a proposed extension of the [signed Giuga draft](https://github.com/CherryRum/math-results/blob/57aee9d6e1633609c63ddf52df693f26fbe9dff5/results/signed-giuga/paper/SignedGiuga.pdf). It uses the translated graph estimate developed separately in the [interpolation note](Graph.md). The analytic argument here is on paper. No Lean verification of the full estimate or priority claim is implied.

## Statement

Write $S(n)=\sum_{p\mid n}1/p$ over the distinct prime divisors. For positive integers $b$ and nonzero integers $h$, consider composite $n$ satisfying

$$
bS(n)-h/n\in\mathbb Z.
$$

Remove the family

$$
n=dq,\qquad d=h/b\in\mathbb Z,\qquad d\ge2,\qquad
\operatorname{rad}(d)\mid b,\qquad q\text{ prime},\quad q\nmid d.
$$

Every removed integer is a solution, since $bS(d)$ is integral and $b/q=h/(dq)$. For fixed $b,h$ this family, if present, has order $x/\log x$ up to $x$ by the prime number theorem. It is empty when $b=1$.

Put $L=\log X$, $T=\log L$, $M=\lfloor(L/T)^{1/3}\rfloor$ and $F(X)=(LT^2)^{1/3}$. For all sufficiently large $X$, uniformly in

$$
1\le b\le\exp(10^{-12}F(X)),\qquad
h\in\mathbb Z\setminus\{0\},\qquad X\exp(-L/(24M))\le Y\le X,
$$

the proposed number of remaining solutions in $(X,X+Y]$ is

$$
\ll \sqrt{Y}\exp(-cF(X))+|h|\mathbf 1_{\{2h^2>bX\}}
$$

for some absolute $c>0$. In the global bound the additive term is $O(|h|)$, charged once, independently of the number of intervals.

## Reduction and exceptional cases

Let $u$ be the product of the distinct primes dividing $n$ but not $b$, and write $n=du$. For $p^a\Vert n$, multiplication by $n$ and reduction modulo $p^a$ give $bn/p\equiv h\pmod{p^a}$. When $p\nmid b$, this forces $v_p(h)=a-1$. When $p\mid b$, it gives $p^a\mid h$. Consequently $d=\gcd(n,|h|)$, since each prime of $u$ occurs in $h$ to exactly one power less than in $n$. In particular $d\mid h$, and, on writing $e=h/d$,

$$
(u,be)=1,\qquad u\text{ squarefree},\qquad k=bS(u)-e/u\in\mathbb Z.
$$

The omitted terms $b/p$ for $p\mid b$ are integral. **The integers $d,u$ need not be coprime.** For example $b=1,h=2,n=60$ gives $d=2,u=30$.

**Separating the bad cofactors.** Discard $n\le4|h|$ once globally. Next suppose there is some $p\mid u$ with $br\le |h|$ for $r=n/p$. Put $\delta=1$ if $p\nmid r$ and $\delta=0$ otherwise. Then

$$
bS(n)-h/n=bS(r)+\frac{\delta br-h}{n}.
$$

If $\delta br-h=0$, we have $h=br$, $p\nmid r$ and $bS(r)$ integral. The reduced denominator of $S(r)$ is $\operatorname{rad}(r)$ because $S(r)=S(\operatorname{rad}(r))$ has squarefree denominator and reduction modulo each prime factor preserves it. Thus $\operatorname{rad}(r)\mid b$ and $r\ge2$ by compositeness. This is exactly the removed family.

Otherwise the correction has absolute value strictly between $0$ and $1/2$. The integer on the left is the unique nearest integer to $bS(r)$. Hence each fixed $r,\delta$ determines at most one $n$. These exceptional cases cost at most $2\lfloor |h|/b\rfloor$ further integers globally. They occur only when $n\le 2 h^2/b$, since $p\mid br-h$ by $p\mid u$ unless $br=h$. In the latter case with nonzero correction we have $p\mid r$, hence $n\le r^2\le h^2/b^2$. Also $4|h|<X$ for $|h|\le\sqrt{bX/2}$ and large $X$. This proves the indicator restriction in the interval estimate.

The remaining $n$ satisfy $u>1$ (else $n=d\le |h|$), $bu/p>|e|$ for every $p\mid u$, and $|h|<X/2$ since $n\le2X$. The argument allows $u$ to be prime.

Write $K=\omega(u)$. For any proper divisor $D\mid u$ let $p$ be the least prime of $u/D$. By squarefreeness and the bound just proved,

$$
\frac1D\le k-bS(D)=bS(u/D)-e/u\le\frac{b(K+1)}p.
\tag{1}
$$

The lower bound uses integrality after multiplication by $D$. In particular, every prime in increasing order is at most $b(K+1)$ times the preceding product. The ordinary divisors of each prefix $P$ therefore cover all scales between $1$ and $P$ within a factor $b(K+1)$.

## Absorbing the variable multiplicities

Summing a separate squarefree estimate over every $d\mid h$ would introduce the factor $\sum_{d\mid |h|}d^{-1/2}$. We instead vary most of $d$ inside the counting argument.

Call $p$ marked when $p\nmid b$, $p\mid h$, and $p^{v_p(h)}\le L^4$. Define

$$
V(D)=\prod_{\substack{p\mid D\\p\ \mathrm{marked}}} p^{v_p(h)},\qquad
w(D)=D\sqrt{V(D)},\qquad \ell=d/V(u),\qquad m=n/\ell=V(u)u.
$$

Group by $\ell$ only. A prime of $\ell$ either divides $b$ or occurs with the full exponent of $|h|$ and prime power $>L^4$. Thus

$$
\sum_{\ell\ \mathrm{possible}}\ell^{-1/2}
\le
\prod_{p\mid b}(1-p^{-1/2})^{-1}
\prod_{\substack{p^a\Vert h\\p^a>L^4}}(1+p^{-a/2})
\le \exp\big(O(\sqrt{\log(2b)}+L^{-1})\big)=\exp(o(F(X))).
\tag{2}
$$

For the first product, the $i$th prime is at least $i+1$ and $\omega(b)\ll\log(2b)$. For the second, $\omega(|h|)=O(L)$.

If $\ell>X^{2/3}$, there are at most $|h|/X^{2/3}$ such divisors of $|h|$, by counting the complementary divisors. Each contributes at most $1+Y/X^{2/3}$ integers, hence the total is $O(|h|X^{-1/3})$. These cases cost $O(|h|)$ even after summing over dyadic $X\ge1$ and are absent for $|h|\le\sqrt{bX/2}$. Henceforth $\ell\le X^{2/3}$.

For fixed $\ell$ the integer $m$ lies in an interval of length $y=Y/\ell$. As $\operatorname{rad}(m)=u$, we have $bS(m)-(h/\ell)/m=k$. For $p\mid u$ and $a=v_p(m)$ reduce after multiplying by $m$, then multiply by $p$ to get

$$
b m\equiv p h/\ell\pmod{p^{a+1}}.
$$

Here $a=1+v_p(h)$ for marked primes and $a=1$ for other primes of $u$. Thus for any prescribed $D\mid u$, the integer $m$ lies in a single residue class modulo $D^2 V(D)=w(D)^2$, independently of the marked primes outside $D$. The number of completions is at most $1+y/w(D)^2$.

The weights $w$ are multiplicative on coprime integers. A marked prime has weight at most $L^6$. An unmarked prime has weight $p$, bounded by $b(K+1)$ times the preceding prefix weight by (1). With $J=bL^6$, the intervals $[w(D),Jw(D)]$ for $D\mid P$ cover $[1,Jw(P)]$ for each prefix $P$. This follows by adjoining each next prime and taking the union with the dilated cover, whose left endpoint is at most the previous right endpoint.

## Crossing the threshold

Since $w(u)^2=(n/\ell)u>y$, let $q$ be the first prime for which $w(aq)>\sqrt y$, where $a$ is the product of all earlier primes. Put $\beta=\log q$ and $t=\log(w(aq)/\sqrt y)>0$. The fixed parameters of the graph estimate are

$$
U=\frac L{4M},\quad r=32M,\quad
H=\left\lfloor\exp\frac L{10^5 M^2}\right\rfloor,\qquad G=\frac{\log H}{10^4}.
$$

In particular $G=(10^{-9}+o(1))F(X)$, $T=o(G)$ and $G=o(L/M)$.

**Small crossing prime.** If $\beta<L/(3M)$, take $D\mid aq$ with $\sqrt y/J\le w(D)\le\sqrt y$. Since $\ell\le X^{2/3}$, we have $\log w(D)\ge L/7$ for all sufficiently large $X$. Each prime factor of $D$ has log weight at most $L/(3M)$, since a marked prime has log weight at most $6T$. Therefore $\omega(D)\ge 3M/7$. For $m_0=\lfloor M/3\rfloor$, the number of possibilities for $D\le\sqrt y$ is at most

$$
\frac{\sqrt y}{m_0!}\left(\sum_{p\le \sqrt y}\frac1p\right)^{m_0}
\le \sqrt y\exp(-(1/9+o(1))F(X)).
$$

Here $\sum_{p\le X}1/p=O(T)$ follows from the Euler product at $1+1/L$. Multiply by $1+J^2$ to allow all completions. The loss $2\log b+O(T)$ in the exponent is harmless.

**Large crossing prime.** Suppose $\beta\ge L/(3M)$. Then $q>L^4$, so every marked prime of $u$ already divides $a$. In particular $V(a)=V(u)$ and $w(aq)=qw(a)$. Thus $0<t\le\beta$. Group by $j=\lfloor\beta\rfloor$, $\lfloor t\rfloor$ and $k$, splitting also into the three ranges below. Since $K\ll L$ and $|e|/u=|h|/n<1$, the number of groups is $O(bL^3)$.

Put $\xi=\exp(j/2-4T)/\sqrt b>1$. Choose an ordinary divisor $W\mid u$ with $\xi/(b(K+1))\le W\le\xi$. This uses the ordinary covering property proved from (1). Since $W<q$, it divides $a$. Take $D=a$ or $D=aq$, with $D<u$, and write $D=CW$. Then

$$
0<k-bS(C)-bS(W)\le b(K+1)\exp(-j)<\xi^{-2}.
$$

The reduced denominator of $bS(W)$ is exactly $W$, including when $W=1$, because $W$ is squarefree and coprime to $b$. Separation of distinct reduced fractions of denominator at most $\xi$ gives at most one $W$ for each $C$ and group. This recovers $D$ without knowing $q$. Also

$$
C\le w(D)\,b^{3/2}\exp(-\beta/2+O(T)).
\tag{3}
$$

When ranks, weights or counts depend on $\beta,t$ inside a group, replacing both by their integer parts costs at most an absolute factor in each of these estimates.

* If $t<\beta/2-G$, take $D=aq$. This is proper because $u=aq$ would imply $2t=\log(nu/Y)>\log q$. By (3) there are at most $\sqrt y\,b^{3/2}\exp(-G+O(T))$ choices, each with at most one completion.
* If $t>\beta/2+G$, take $D=a$. There are at most $\sqrt y\, b^{3/2}\exp(t-3\beta/2+O(T))$ choices, each with at most $2\exp(2\beta-2t)$ completions. The product has the same bound as above.
* If $|t-\beta/2|\le G$, take $D=a$. The number of choices for $C$ is at most $\sqrt y\, b^{3/2}\exp(-j+G+O(T))$. Fix one and recover $a$. Now $V(u)=V(a)$ fixes $d=\ell V(a)$ and $e=h/d$. This equality is why the marked primes were chosen small.

For the last range write $u=aqv$, and set $A(a)=aS(a)$. Since $a$ is squarefree, $(A(a),a)=1$. Fix $c_0$ by $c_0A(a)\equiv1\pmod a$. This translation depends only on $a$, independently of $b,e$ and the completion. The congruence $b A(a)qv\equiv e\pmod a$ gives $ec_0\equiv bqv\pmod a$. Put $z=(bav-e)/q$, a positive integer. Then

$$
(q+ac_0)z+e=a(bv+c_0 z),\qquad
e(bv+c_0 z)\equiv bv(e+qz)\equiv0\pmod a.
$$

As $a\mid u$ and $\gcd(e,u)=1$, we may cancel $e$ in the last congruence. Thus all completions are on a single translated graph modulo $N=a^2\le y\le X$, and

$$
0<\frac zN<\frac{2bu}{(aq)^2}
=\frac{2bn}{Y}\exp(-2t)
\le 4 b\exp\!\left(\frac L{24M}-\frac L{3M}+2G\right)\le e^{-U}.
$$

By the [translated graph estimate](Graph.md) of Sections 4 and 5 of the signed Giuga draft, each block of length $H$ (use the block start plus $ac_0$ for the shift and $-e$ for the residue) has at most $H^{1-1/400}$ distinct $q$. Covering $[\exp(j),\exp(j+1))$ requires $O(\exp(j)/H)$ such blocks with integer left endpoints. Each $q$ has at most one completion by $w(aq)^2>y$. The product with the number of $C$ is at most

$$
\sqrt y\,b^{3/2}\exp\!\left(G-\frac{\log H}{400}+O(T)\right)
\le \sqrt y\,b^{3/2}\exp(-G+O(T)).
$$

Summing the three large-prime ranges over their groups costs at most $\exp(\tfrac52\log b+O(T))$ relative to $\sqrt y\exp(-G)$. Since $\tfrac52\log b\le2.5\cdot10^{-12}F(X)$, the saving survives. Finally sum over $\ell$ using (2). This proves the stated implication from the uniform translated graph estimate.

## Consequences

For all sufficiently large $x$ and $b\le\exp(5\cdot10^{-13}F(x))$, with arbitrary $h\ne0$, the count up to $x$ outside the exceptional family satisfies

$$
\ll \sqrt x\exp(-c'F(x))+|h|.
$$

Discard the bad cofactors and $n\le4|h|$ once globally as above. Use dyadic intervals $(X,2X]$ down to $X\ge x^{1/3}$, with $F(X)\ge F(x)/2$, and count the initial remainder trivially. The error for the large divisors $\ell$ sums to $O(|h|)$ by the geometric decay of $X^{-1/3}$.

For $b=1$ there are no exceptional composites. Summing over $0<|h|\le B$ bounds the number of composites with at least one such residue by

$$
\ll B\sqrt x\exp(-c'F(x))+B^2.
$$

Compare [Grau and Sánchez Galán, Corollary S1, pp. 14–15](https://arxiv.org/pdf/2612.08266#page=14), which gives $\ll B\sqrt x+B^3$ and an individual bound $\ll \sqrt x\sum_{t\mid |h|}t^{-1/2}+h^2$. Their supplement treats the squarefree coprime version with a multiplier. The extension proposed here uses a weighted covering argument to avoid the divisor-sum loss while allowing arbitrary prime powers in $n$. Neither bound decides whether the sets for $b=1,h=\pm1$ are infinite.
