# A weighted divisor exchange near a rational centre

Yulin Liu · Research note for independent review

## 1. Statement

Fix an integer $k\ge1$. For each positive integer $m$ put
$$
S_k(m)=\sum_{p\mid m}p^{-k},\qquad S_k(1)=0,
$$
where the sum is over distinct prime divisors. Let $(B_p)_p$ be independent Bernoulli variables with $\Pr(B_p=1)=1/p$, and put $Z_k=\sum_p B_p p^{-k}$. The expectation is finite, so the sum converges almost surely.

For a rational number $t=a/b$ in lowest terms, $b\ge1$, define the exact-support event
$$
\mathcal A_t=\{\text{there exists a squarefree }d\ge1
   \text{ with } S_k(d)=t\text{ and }B_p=1\text{ for all }p\mid d\}.
$$
This definition imposes no condition on primes outside $d$. For squarefree $d$ the reduced denominator of $S_k(d)$ is exactly $d^k$. Indeed, after multiplication by $d^k$, only the term indexed by $p$ is nonzero modulo each $p\mid d$. Thus the possible $d$ is unique and must satisfy $d^k=b$. If no such $d$ exists, $\mathcal A_t$ is empty. At $t=0$ take $d=1$, so the event is certain.

**Theorem.** For $s>0$ let $\lambda=s^{-1/k}$. Then
$$
\boxed{\displaystyle
\Pr\big(\,|Z_k-t|\le s,\ \mathcal A_t^{\,c}\big)
 \ll \min\{1,b^{1/k}\lambda^{-1/2}\}.}
\tag{1}
$$
The constant is absolute. For $k=1$ and $t=1/2$ this bounds the probability originating from the branch $B_2=0$ by $O(\sqrt s)$. For general $k$, at $t=2^{-k}$ the same branch contributes $O(s^{1/(2k)})$.

We sum over several possible divisors at once. The totient weights in this sum cancel the mass of the removed factors exactly. A second weight records pairs of comparable prime factors left in the complementary divisor.

## 2. Finite products and recovery from a complement

For a finite cutoff $z\ge2$, set
$$
P_z=\prod_{p\le z}p,\qquad
N_z=\prod_{\substack{p\le z\\ B_p=1}}p,\qquad
M_z=\prod_{p\le z}(1-1/p).
$$
For $N\mid P_z$, independence gives
$$
\Pr(N_z=N)=\frac{M_z}{\varphi(N)}.
\tag{2}
$$

It suffices first to bound the probability of $N_z$ belonging to the family $\mathcal F_z$ of squarefree divisors $N\mid P_z$ such that
$$
|S_k(N)-t|\le2s,\qquad S_k(D)\ne t\quad\text{for every }D\mid N.
\tag{3}
$$
The second condition applies to every prefix product, including the empty and complete ones. We may assume $\lambda\ge64 b^{2/k}$, as otherwise the right side of (1) without its implied constant is at least $1/8$. Take
$$
Y=\sqrt\lambda/8.
$$
In particular $Y\ge1$, $4sY^{2k}<1$ and $4bsY^k\le1$. The separation from $t$ gives
$$
|S_k(D)-t|\ge\frac1{bD^k}\qquad (D\mid N,\ N\in\mathcal F_z).
\tag{4}
$$
Taking $D=N$ proves $N>Y$.

For each $N\in\mathcal F_z$ allow **every** divisor $V\mid N$ with $V\le Y$, and let $C=N/V$. At a fixed $C$, at most one such $V$ is possible. Indeed, $\gcd(C,V)=1$ by squarefreeness, so $S_k(V)$ lies in the interval of length $4s$ centred at $t-S_k(C)$. Two distinct $V_1,V_2$ give distinct reduced denominators and therefore
$$
|S_k(V_1)-S_k(V_2)|\ge(V_1V_2)^{-k}\ge Y^{-2k}>4s.
\tag{5}
$$

## 3. The deterministic exchange

For a squarefree integer $C$ define
$$
B^*(C)=1+\sum_{\substack{u<v,\ u\mid C,\ v\mid C\\u,v\ {\rm prime}}}
              (u/v)^k.
$$
We claim that every $N\in\mathcal F_z$ satisfies
$$
\boxed{\displaystyle
\sum_{\substack{V\mid N\\V\le Y}}\varphi(V)B^*(N/V)
   \ge \frac{1-e^{-1}}{2(4b)^{1/k}}Y.}
\tag{6}
$$

Form a divisor $W$ greedily. Inspect the prime factors of $N$ in **decreasing** order. Start with one, and multiply the current product by the inspected prime exactly when the new product does not exceed $Y$. Since $N>Y$, at least one prime is omitted. After all inspections, put
$$
C_0=N/W,\qquad p=\min\{q:q\mid C_0,\ q\ {\rm prime}\},\qquad
P=\prod_{\substack{q\mid N,\ q<p\\q\ {\rm prime}}}q,\qquad R=Y/W.
$$
In this notation $p$ is the **smallest** omitted prime, which is the last omitted prime in the inspection order. Every prime smaller than $p$ was retained. The product when $p$ was rejected was therefore $W/P$, so
$$
pW/P>Y,\qquad p>RP,\qquad R\ge1.
\tag{7}
$$

Define
$$
A=\sum_{\substack{q\mid W,\ q>p\\q\ {\rm prime}}}(p/q)^k,\qquad
B=\sum_{\substack{q\mid C_0\\q\ {\rm prime}}}(p/q)^k.
$$
The term $q=p$ occurs in $B$. Since $P\le Y$, (3), (4) and $4bsY^k\le1$ imply
$$
\frac1{bP^k}\le |S_k(P)-t|
 \le 2s+\frac{A+B}{p^k},
\quad\text{hence}\quad
A+B\ge\frac{(p/P)^k}{2b}>\frac{R^k}{2b}.
\tag{8}
$$
There are two cases.

**A large complementary sum.** If $B\ge R^k/(4b)$, every divisor $V\mid W$ has $C_0\mid N/V$ and $B^*(N/V)\ge B$. The term $1$ in $B^*$ covers $q=p$ and the other terms include the pairs $(p,q)$ from $C_0$. Using $\sum_{V\mid W}\varphi(V)=W$ and $B\ge1$ gives
$$
\sum_{V\mid W}\varphi(V)B^*(N/V)
 \ge WB\ge W B^{1/k}\ge Y/(4b)^{1/k}.
$$

**A large retained sum.** Otherwise $A>R^k/(4b)$. In addition to all divisors $V\mid W$, use the divisors $V=pV'$ with $V'\mid W$ that omit at least one prime $q>p$ of $W$. Each is at most $pW/q<W$, so all are allowed. These divisors are distinct from the original divisors of $W$.

To count the weight without multiplicity, note that under weights $\varphi(V')/W$ on $V'\mid W$, each $q\mid W$ is present independently with probability $(q-1)/q$. This follows by multiplying the two local weights $1$ and $q-1$ for each prime. Thus, ignoring the factor $B^*\ge1$, the combined weight is exactly
$$
W\left[1+(p-1)\left(1-
      \prod_{\substack{q\mid W,\ q>p\\q\ {\rm prime}}}(1-1/q)\right)\right].
\tag{9}
$$
Put $U=\sum_{q\mid W,\ q>p,\ q\ {\rm prime}}p/q$. The product in (9) is at most $e^{-U/p}$. The inequalities $p-1\ge p/2$ and $1-e^{-x}\ge(1-e^{-1})\min(1,x)$ give a lower bound
$$
\frac{1-e^{-1}}2\,W\min(p,U).
$$
By $k\ge1$, $U\ge A^{1/k}>R/(4b)^{1/k}$. Also $p>R$ by (7). This proves (6) in the second case as well.

## 4. Expected weight and the infinite tail

Since $u<v$ and $k\ge1$,
$$
\begin{aligned}
\mathbb E B^*(N_z)
&=1+\sum_{\substack{u<v\le z\\u,v\ {\rm prime}}}\frac{(u/v)^k}{uv}\\
&\le1+\sum_{v\ {\rm prime}}\frac{\pi(v)}{v^2}\ll1 .
\end{aligned}
\tag{10}
$$
Indeed, a dyadic interval $[2^j,2^{j+1})$ contributes $O(j^{-2})$ by Chebyshev's bound for the number of primes, once for the number of $v$ and once for $\pi(v)$.

Multiply (6) by $M_z/\varphi(N)$ and sum over $N\in\mathcal F_z$. The factors $V$ and $C=N/V$ are coprime. For each possible $C$ there is at most one $V$ by (5), giving
$$
\begin{aligned}
\frac{1-e^{-1}}{2(4b)^{1/k}}Y\,\Pr(N_z\in\mathcal F_z)
&\le M_z\sum_{N\in\mathcal F_z}
        \sum_{\substack{V\mid N\\V\le Y}}\frac{B^*(N/V)}{\varphi(N/V)}\\
&\le M_z\sum_{C\mid P_z}\frac{B^*(C)}{\varphi(C)}
=\mathbb E B^*(N_z).
\end{aligned}
$$
By (10) this proves the estimate uniformly in $z$.

If $|Z_k-t|\le s$ and $\mathcal A_t$ fails, then no divisor of any $N_z$ can have value $t$. Since $S_k(N_z)\to Z_k$ almost surely, the inequality $|S_k(N_z)-t|\le2s$ holds eventually along the integer cutoffs. Fatou's lemma for the indicators gives
$$
\Pr(|Z_k-t|\le s,\ \mathcal A_t^{\,c})
 \le\liminf_{z\to\infty}\Pr(N_z\in\mathcal F_z).
$$
This proves (1) without any regularity assumption on the distribution at the two endpoints.

**A simultaneous integer version.** The same $O(s^{1/(2k)})$ bound holds for the event that $Z_k$ is within $s$ of *some* positive integer. In the finite proof choose an integer $j\ge1$ for each qualifying $N$. No $S_k(D)$ is a positive integer, so (4) holds with $b=1$ throughout. At fixed $C$, distinct $V$ yield fractions $S_k(V)-j$ with different reduced denominators, even if $j$ varies. They all lie within $2s$ of $-S_k(C)$, so the argument of (5) still applies. The rest of the proof is unchanged.

**Scope.** This is a paper proof. The only quantitative prime input is Chebyshev's upper bound. It does not rely on a numerical search or on a conjectural estimate for primes. The accompanying Lean files cover finite lemmas. They do not establish the full probability estimate. OpenAI Codex assisted with the argument and writing. No priority claim is made.
