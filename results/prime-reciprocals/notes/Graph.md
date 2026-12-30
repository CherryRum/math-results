# The translated graph estimate by rational interpolation

Technical note for verification · 30 December 2026

This note expands Sections 4 and 5 of the [signed Giuga draft](https://github.com/CherryRum/math-results/blob/57aee9d6e1633609c63ddf52df693f26fbe9dff5/results/signed-giuga/paper/SignedGiuga.pdf). All polynomials below have rational or integral coefficients. The two interpolation arguments replace the use of complex roots. The conclusion in this note is a paper argument.

## Uniform claim

Let $L$ tend to infinity and define

$$
M=\lfloor (L/\log L)^{1/3}\rfloor,\quad
r=32M,\quad U=L/(4M),\quad
H=\left\lfloor \exp\!\left(\frac{L}{10^5 M^2}\right)\right\rfloor,\quad
B=\lfloor H^{1/3}\rfloor .
$$

For arbitrary integers $a,f$ and $1\le N\le \exp(3L)$, consider

$$
(a+h)z\equiv f\pmod N,\qquad
h,z\in\mathbb Z,\quad 0\le h\le H,\quad 0<|z|\le Z=\lfloor N\exp(-U)\rfloor.
$$

For all sufficiently large $L$ the number of distinct $h$ is at most $H^{1-1/400}$. No bound on $a,f$ or coprimality assumption on $f,N$ is needed.

## 1. A finite divisor count

Suppose $Q\in\mathbb Z[X]$ is primitive of degree $1\le s\le r$, and $R\ge1$ is an integer with $\log R\le L^8$. Denote by $D(Q,R)$ the number of integers $0\le h\le H$ with $\gcd(R,Q(h))>B^s$. Set $m=\omega(R)\le L^8/\log 2$ and $\eta=1/100$. We have the finite bound

$$
D(Q,R)\le 2sH B^{-\eta}\exp(300(m+1)^{\eta})+
s m(1+H/B^2).
\tag{A}
$$

To see this, first allow any polynomial of degree at most $s$ whose coefficients together with $R$ have gcd one. There are at most $s$ nonnegative integers $a_i$ such that

$$
\gcd(R,Q(h))\mid\prod_i (h-a_i)
$$

for every nonnegative integer $h$. Induct on $s$, using the empty product if the polynomial is constant or $R=1$. Choose $a$ by maximizing the gcd separately at every prime power exactly dividing $R$ and combining by the Chinese remainder theorem. Then $g=\gcd(R,Q(a))$ is divisible by $\gcd(R,Q(h))$ for every $h$. Write $Q(X)-Q(a)=(X-a)Q_1(X)$. The coefficients of $Q_1$ together with $g$ have gcd one, since a prime dividing all of them would divide $R$ and every coefficient of $Q$. For $v=\gcd(R,Q(h))$, we have $v\mid g$ and $v\mid(h-a)Q_1(h)$. Thus $v/\gcd(v,h-a)$ divides $\gcd(g,Q_1(h))$, proving the assertion by induction.

If the gcd exceeds $B^s$, at least one $\gcd(R,h-a_i)$ exceeds $B$, since the product of these gcds is divisible by $\gcd(R,Q(h))$. This follows prime by prime and also holds if one difference is zero. The least divisor $w>B$ of that larger gcd is prime or satisfies $w\le B^2$, by factoring a composite $w$ into two proper divisors. For each $a_i,w$ there are at most $1+H/w$ candidates. The primes $w>B^2$ give the second term in (A). For the other values use $1+H/w\le2H/w$ and

$$
\sum_{\substack{w\mid R\\w>B}}\frac1w\le B^{-\eta}
 \prod_{p\mid R}(1-p^{-1+\eta})^{-1}.
$$

The logarithm of the product is at most $3\sum_{i=1}^{m}(i+1)^{-1+\eta}\le300(m+1)^\eta$. Indeed the $i$th prime is at least $i+1$ and $-\log(1-x)\le3x$ on $[0,2^{-0.99}]$. This proves (A).

Since $\log H\ge L^{1/3}(\log L)^{2/3}/10^5-\log2$ for large $L$, the quantities $\log(2r)$, $\log(m+1)$ and $(m+1)^\eta=O(1+L^{0.08})$ are all $o(\log H)$ uniformly. Using $B\ge H^{1/3}/2$, (A) gives $D(Q,R)\le H^{1-1/300+o(1)}$.

## 2. From the determinant to a rational function

If $Z=0$ there are no points. If at most $2r$ abscissas occur the claim is immediate for large $L$. Otherwise retain one $z$ per abscissa and form rows

$$
1,h,\ldots,h^{r-1},\quad z,zh,\ldots,zh^r.
$$

For any square minor of order $2r+1$, and for $j=r,\ldots,1$ in that order, replace column $zh^j$ by $zh^j+azh^{j-1}-fh^{j-1}$. The determinant is unchanged and $N^r$ divides it. By the original rows its absolute value is at most $(2r+1)!H^{r(2r+1)}Z^{r+1}$. This bound divided by $N^r$ has logarithm at most

$$
(2r+1)\log(2r+1)+0.0208L+3L-8L<0.
$$

Here $r(2r+1)\log H\le(2048+32/M)L/10^5$ and $rU=8L$. Hence the rank $v$ over $\mathbb Q$ is at most $2r$.

Choose a nonsingular $v$ by $v$ minor and append a further column. The signed maximal minors of this block give a nontrivial relation on the chosen rows, which span all rows. Its coefficients have modulus at most $v!\exp(4vL)\le\exp(L^2)$ for large $L$, since the entries were bounded by $\max(1,Z)H^r\le\exp(4L)$. Write the relation as $A(h)=zB_0(h)$, with $\deg A\le r-1,\deg B_0\le r$. Neither polynomial vanishes identically, since $z\ne0$ and there are more than $2r$ abscissas.

Cancel a primitive representative of their gcd over $\mathbb Q$. By Gauss's lemma the quotients $P,Q_0$ are integral and coprime over $\mathbb Q$. At most $r$ abscissas are lost at roots of the gcd. We now have $P(h)=zQ_0(h)$.

**Height by interpolation.** For either original polynomial $A_0$ and its integral factor $V$, select $r+1$ distinct integers $t_i$ from $0,\ldots,2r$ at which $A_0(t_i)\ne0$. At each,

$$
|V(t_i)|\le |A_0(t_i)|\le (r+1)e^{L^2}(2r)^r.
$$

In the Lagrange formula the absolute denominator is at least one and each numerator coefficient is at most $\prod_{j\ne i}(1+|t_j|)\le(2r+1)^r$. Hence

$$
\max_j |[X^j]V|\le(r+1)^2 e^{L^2}\big(2r(2r+1)\big)^r\le e^{2L^2}.
$$

This applies to both $P$ and $Q_0$.

## 3. Two denominator cases

**Nonconstant.** Let $s=\deg Q_0\ge1$ and $v=\deg P$. The map $(C,D)\mapsto CP+DQ_0$ with $\deg C<s,\deg D<v$ is invertible over $\mathbb Q$ onto polynomials of degree below $s+v$. The kernel is zero by coprimality and the dimensions coincide. For $v=0$ take $D=0$. In monomial bases the integral matrix has determinant of absolute value $R$ satisfying

$$
1\le R\le(2r)!\exp(4rL^2),\qquad \log R\le L^8.
$$

Applying the adjugate to the constant polynomial one gives integral polynomials whose combination of $P,Q_0$ equals $R$ up to sign. Hence $Q_0(h)\mid R$. Let $Q$ be its primitive part.

At most $3sB$ integers in the interval have $|Q(h)|\le B^s$. Otherwise choose $s+1$ of these integers successively, each time taking the least remaining one and discarding the next integers strictly less than $3B$ away. At most $3B$ are consumed per choice. Their pairwise distances are at least $3B$, so Lagrange interpolation bounds the absolute leading coefficient by

$$
(s+1) B^s/(3B)^s=(s+1)/3^s<1,
$$

which is impossible for a nonzero integer. At each other point $\gcd(R,Q(h))=|Q(h)|>B^s$. Apply (A).

**Constant.** Let $J=P/Q_0$ be the nonzero rational polynomial, $s=1+\deg J\le r$. If fewer than $s$ abscissas survive there is nothing to show. Interpolating $J$ at $s$ such integers gives $|\operatorname{lc}(J)|\le s Z$ because $|J(h)|=|z|\le Z$ and all differences are nonzero integers. Write

$$
\frac{(a+X)J(X)-f}{N}=\frac{u}{R}Q(X)
$$

with $Q$ primitive integral of degree $s$, $u\ne0$, $R>0$ and $\gcd(u,R)=1$. The left side is integral at each surviving abscissa, hence $R\mid Q(h)$. Clearing the polynomial coefficients gives $R\mid N|Q_0|$ by primitivity, so $\log R\le 3L+2L^2\le L^8$. Comparing leading coefficients yields

$$
1/R\le |\operatorname{lc}(J)|/N\le sZ/N,\qquad R\ge e^U/s>B^s,
$$

since $s\log B\le32L/(3\cdot10^5 M)$ and $\log s=o(U)$. Apply (A) once more.

In either case the total is bounded by $2r+3rB+H^{1-1/300+o(1)}$. Since $\log r=o(\log H)$ and $1/300-1/400=1/1200>0$, this is at most $H^{1-1/400}$ for all sufficiently large $L$, uniformly in $a,f,N$. $\square$
