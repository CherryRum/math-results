# Local counts for reciprocal sums of prime divisors

**Yulin Liu** · 30 December 2026 · [中文](README.zh-CN.md) · [Verification log](logs/verification.log)

Write $S(n)=\sum_{p\mid n}1/p$ with one term per distinct prime divisor, and $S(1)=0$. For instance $S(12)=5/6$. How often does $S(n)$ lie within $1/\sqrt n$ of a prescribed real number? Even two reduced fractions with the same denominator can have different answers. The two prime divisors of $6$ give $5/6$ and cannot give $1/6$.

## 1. Local counts at fixed and moving centres

[Research draft](paper/LocalCounts.pdf) · [LaTeX](paper/LocalCounts.tex) · [Separate treatment of rational centres](notes/Rational.md)

For fixed $0<\theta<1$ and $c>0$, let $D_x(X)$ count all integers in $(X,2X]$ with $|S(n)-x|\le c n^{-\theta}$. Put $B_\theta=\omega(1/\theta)/\theta$, where $\omega$ is Buchstab's function. The paper derives the following limit at each fixed real $x$.

$$
\lim_{X\to\infty}\frac{\log X}{X}D_x(X)=
\begin{cases}
 B_\theta/\varphi(d), & x=S(d),\ d\text{ squarefree},\\
 0, & \text{otherwise}.
\end{cases}
$$

At $\theta=1/2$, the coefficients for $0,1/2,5/6$ are $1,1,1/2$. At $1/6,1/4,1$ the counts are $O_c(X^{3/4}\log^2 X)$. Section 1 gives a formula uniform in the moving centre, with error $O_{\theta,c}(X/\log^2 X)$. The argument uses the prime number theorem and a rough-number estimate. Section 5 constructs irrational centres with arbitrarily slow convergence. Section 6 gives bounds at $\sqrt2$ and $\pi$ using Diophantine approximation.

**Finite result in Lean.** Let $U,H,Y$ be positive integers, $3(1+\lfloor\log_2 U\rfloor)H^2\le Y$ and $V=\lfloor U/H\rfloor$. Among $1\le n\le U$ satisfying $|S(n)-x|Y^2\le 1/3$ one can delete at most $V(1+\lfloor\log_2 V\rfloor)$ integers so that all remaining integers have the same prime factors up to $Y$. Their common product is below $H$. The bound is zero at $V=0$. See [RealWindow.dichotomy](proofs/RealWindow.lean).

The key is recovery from a fraction. If a product $W$ of some distinct prime divisors lies between $H$ and $Y$, remove it from the radical of $n$. For fixed remaining factors, different candidates for $W$ would yield reduced fractions at least $1/Y^2$ apart. The allowed interval is too short to contain two. Counting the possible remainders bounds the exceptional set.

The [rational criterion](proofs/RationalTarget.lean) and [finite bound off the main family](proofs/RationalWindow.lean) treat a reduced fraction $a/b$ directly. The value is attained precisely when $b$ is squarefree and $a=\sum_{p\mid b} b/p$.

## 2. A threshold at two

[Research draft](paper/Threshold.pdf) · [LaTeX](paper/Threshold.tex) · [Text](notes/Threshold.md) · [Sharper bound](notes/Sharper.md)

Count only composite integers and write $\|z\|$ for distance to the nearest integer. Let

$$
C_A(X)=\#\{X<n\le2X:\ n\text{ composite},\quad\sqrt n\,\|S(n)\|\le A\}.
$$

For integers $X\ge64$ and $0\le A\le2$ we obtain

$$
C_A(X)^4\le5\,760\,000\,X^3(1+\lfloor\log_2(2X)\rfloor)^8,\qquad
3\,000\,000\,C_2(2^{160})<2^{160}.
$$

Lean checks the [fourth-power bound](proofs/Explicit.lean) and [large example](proofs/Scale.lean) for the rational parameter $a=A^2$. Taking $a=4$ covers all smaller real thresholds by monotonicity. The proof uses the [finite sandwich](proofs/Threshold.lean) and [recovery modulo integers](proofs/Decoding.lean).

On the zero level a prime square gives the scaled value one. For distinct primes $p<q$ the scaled sum is $\sqrt{p/q}+\sqrt{q/p}>2$. The draft derives, for each fixed $A>2$,

$$
C_A(X)\sim4\operatorname{arcosh}(A/2)\frac X{(\log X)^2}.
$$

The appendix gives a paper bound $O(X^{3/4}\sqrt{\log X\,\log\log X})$ for $0\le A\le2$.

## 3. Further notes

* [Concentration of the limiting law](notes/Concentration.md) takes the limit in the sample size first. For $\sum_{p\mid n}p^{-k}$ with $k$ a fixed positive integer, the proposed leading term for the largest probability in an interval of length $\varepsilon$ is $k e^{-\gamma}/\log(1/\varepsilon)$.
* [Weighted Giuga congruences](notes/Weighted.md) and [rational interpolation](notes/Graph.md) address the condition $bS(n)-h/n\in\mathbb Z$. Lean checks the [denominator identity](proofs/Weighted.lean), [common modulus](proofs/Spacing.lean), [universal translation](proofs/Shift.lean) and [classification of prime families](proofs/Family.lean). For fixed $d>0$ there are arbitrarily large primes $q$ with $n=dq$ satisfying the condition exactly when $h=bd$ and every prime factor of $d$ divides $b$.

## Verification and provenance

The [log](logs/verification.log) records a fresh build of 16 modules under Lean 4.36.0 and an empty-kernel replay and comparison of 12,339 declarations for 66 targets. The only axioms are propext, Classical.choice and Quot.sound. No hypothesis on zeta zeros is used. The analytic estimates, limiting laws and asymptotic improvements in the drafts are paper arguments for independent review. Giuga's conjecture remains open. No priority claim is made.

With Git and elan installed, run in this directory

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
bash verify.sh
~~~

A Lake project with the pinned Mathlib revision can supply the dependencies instead of a second download. Replace the last two commands with

~~~sh
bash verify.sh /absolute/path/to/project
~~~

Divisor and Density are reused from [the signed Giuga release](https://github.com/CherryRum/math-results/tree/studies-v1.2.0/results/signed-giuga/lean). ReciprocalBase extracts the definition and product formula from Recover. The [checker](proofs/Replay.lean) adapts RunTulsiReplay from goldbach-local. See the [upstream license](LICENSE.goldbach-local). OpenAI Codex assisted with research, drafting and formalization.
