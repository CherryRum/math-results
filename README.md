# Mathematical studies in Lean

**Yulin Liu** · Independent researcher · [中文](README.zh-CN.md) · [Releases](https://github.com/CherryRum/math-results/releases)

## How far can a bandlimited signal be from optimal?

[Research note](results/uniform-stability) · [Five-page paper](results/uniform-stability/paper/Uniform.pdf) · [Offline calculator](https://github.com/CherryRum/math-results/releases/download/studies-v1.6.0/calculator.html) · [Lean archive](https://github.com/CherryRum/math-results/releases/tag/studies-v1.6.0)

An upper bound on exterior positive mass controls the largest spectral and pointwise errors. The calculator also accepts two columns of noisy midpoint readings. With a sufficiently fine mesh, the band constraint lets us dispense with an independent slope bound. Lean checks the estimates and a sample-size threshold.

## Exterior positive mass with prescribed Fourier samples

[Research note](results/exterior-samples) · [Paper](results/exterior-samples/paper/Exterior.pdf) · [Lean archive](https://github.com/CherryRum/math-results/releases/tag/studies-v1.5.0)

At the critical radius, the earlier half-frequency estimate admits an exact two-branch minimum. Lean verifies the value and attainment for $0<\eta\le 1/2$ and uniqueness of the curve parameter in the original class. The draft also relates sharp stability exponents to the positions and multiplicities of zeros. That argument awaits independent review.

## Concentration of sums of reciprocal prime powers

[Research note](results/concentration) · [Paper](results/concentration/paper/Concentration.pdf) · [Download the Lean archive](https://github.com/CherryRum/math-results/releases/tag/studies-v1.4.0)

Given strictly decreasing positive weights $a_p$ on the primes, how many ways can a single sum occur? Score each finite prime set $E$ by $\prod_{p\in E}1/(p-1)$. Outside $0$ and $a_2$ the combined score is at most $79/80$. [Lean verifies this bound](results/concentration/proofs/FullWeights.lean) for every finite family. The draft studies the resulting concentration constant as a function of the real exponent in $a_p=p^{-k}$. The limiting probability statements await independent review.

## Local counts, extremal sets and absolute differences

[Research drafts and Lean archives](https://github.com/CherryRum/math-results/releases/tag/studies-v1.3.0) · [Publication order](PUBLISHING.md)

**[Reciprocal sums of prime divisors](results/prime-reciprocals) · [Local counts](results/prime-reciprocals/paper/LocalCounts.pdf) · [A threshold at two](results/prime-reciprocals/paper/Threshold.pdf)**　How often does $\sum_{p\mid n}1/p$ approach $5/6$ or $1/6$ within $1/\sqrt n$? Lean checks a common set of small prime divisors outside an explicit exceptional set, the rational criterion and a separate bound at the threshold two. The two papers derive asymptotic formulas for independent review.

**[The least possible difference between a sumset and a product set](results/toad-extremal)**　Take at least $\lceil n^2/2\rceil+n$ elements of $\{1,\ldots,n^2\}$, where $n\ge4$. The minimum number of distinct sums which cannot be products is exactly the number of primes between $n^2$ and $(n+1)^2$. The same set minimizes the ordered representation count at every sum. The result leaves the positivity of the minimum open.

**[Layman's question on Sophie Germain primes](results/layman)**　Consecutive positive-order leading differences cannot both be divisible by three. Lean verifies a criterion modulo twelve and the first 513 positive orders of OEIS A080209. The general conjecture remains open.

## Prime differences, possible maxima and signed Giuga congruences

[Source archives and verification records](https://github.com/CherryRum/math-results/releases/tag/studies-v1.2.0) · [Publication order](PUBLISHING.md)

**[The first two Gilbreath differences](results/gilbreath-progressions)**　Additional conjecture (1) in the comments to OEIS A358691 fails already at $k=7$. More generally, for every prescribed positive odd $r$ there are arbitrarily large odd $k$ with $G_1(k)=rk$ and $G_2(k)/k$ as large as desired. Lean checks both the counterexamples and the general theorem.

**[Possible maxima of Toad sets](results/toad-maxima)**　Suppose $A+A\subseteq A\cdot A$ and at most $t$ odd integers up to $\max A$ are missing. For fixed $t$, there are $O(X^{0.895})$ distinct possible maxima in $[X,2X]$. Among primes the bound is $O((t+1)X^{0.395})$. Lean checks the explicit bounds, including a range where $t$ can grow.

**[Signed Giuga congruences](results/signed-giuga) · [Research draft](results/signed-giuga/paper/SignedGiuga.pdf)**　A common translation places prime factors on a modular hyperbola. Lean checks the finite reductions and the connection to Erdős problem 313. The proposed improvement over the square-root count still needs independent verification.

## Three notes on primes and permutations

[Bilingual PDF](results/independent/Three-notes.pdf) · [Eleven independent proofs](results/independent) · [Source and verification archives](https://github.com/CherryRum/math-results/releases/tag/studies-v1.1.0)

### 01　[Remainders from three consecutive primes](results/independent/prime-remainders)

Multiply two consecutive primes and divide by the next prime. The first five remainders are $1,1,2,12,7$. The ratio of odd to even terms rises from $1$ to $3/2$ at the fifth term. What happens to this ratio in the limit?

Number the primes starting at $p_0=2$. If $O_N$ and $E_N$ count odd and even remainders among the first $N$ terms, then

$$
O_N\le 4\sqrt{p_{N+1}},\qquad
\lim_{N\to\infty}\frac{O_N}{E_N}=0.
$$

The estimate leaves open the possibility of infinitely many odd terms.

### 02　[Double descents on seven letters](results/independent/double-descents)

A double descent at $i$ means $w_{i-1}>w_i>w_{i+1}$. Counting the permutations on seven letters with a single double descent according to its position gives

$$
\begin{array}{c|rrrrr}
i&2&3&4&5&6\\\hline
d(7,i)&426&363&462&363&426
\end{array}
$$

The inequality $426/363<462/363$ reverses the prediction in the even branch of Zhu’s Conjecture 6.3. Yufeng Liu’s preprint identifies the same exception. Lean checks all $5{,}040$ permutations here.

### 03　[Euler’s totient at a prime and its successor](results/independent/totient-neighbors)

The ordinary totient increases from $p$ to $p+1$ only for the prime $p=2$. It stays constant at $p=3$ and decreases for every prime $p>3$. This distinction clarifies a formula in Mandal’s paper. At $p=5$ the ordinary and modified totients move in opposite directions.

$$
\begin{aligned}
\varphi(5)&=4>2=\varphi(6),\\
\varphi^+(5)&=5<6=\varphi^+(6).
\end{aligned}
$$

## Other independent proofs

All eleven studies use Lean 4.36.0. Each can be checked separately without assuming the Riemann hypothesis.

**Fourier analysis and integration.** The [bandlimited function problem](results/independent/fourier) has sharp infimum $\max(1-2d,0)$ with a transition at $d=1/2$. The [vanishing moment problem](results/independent/one-moment) gives exact extrema for cosine, hyperbolic cosine and exponential kernels.

**Totients and Diophantine equations.** The [modified totient equation](results/independent/mandal) and [Pell equation](results/independent/pell) give parameter classifications for infinitude and uniqueness, respectively. The [denominator estimates](results/independent/denominators) treat two totient quotients. The [Lehmer bounds](results/independent/lehmer) restrict the size, prime factors and residue of a hypothetical composite solution.

**Combinatorics and probability.** The [recursive splitting model](results/independent/marked-cycles) has a sharp threshold for exact linear recovery. The [Grimm matching criterion](results/independent/grimm) gives a sufficient condition for assigning distinct prime divisors to consecutive composites.

## Square intervals and prime gaps

- [Square intervals](results/square-row-applications) · For almost every prime $2N<p\le4N$ in a fixed reduced residue class, both blocks starting at $\lfloor p/2\rfloor$ and $p$ contain a prime in each row through offset $\lfloor N^{1/5}\rfloor$. The proof extends the A111252 development without RH.
- [Prime-gap applications](results/prime-gap-applications) · Erdős 233 (fourth-log bound), Erdős 462 and the 0.525 exponent. The linked proofs use a third-party RH development. The audit reused cached dependencies. The standalone implications were replayed in an empty kernel.
- [Left to Solve](results/left-to-solve-steps) · Seven files passed the local checker for Lean 4.33.1. [PR #403124](https://github.com/lefttosolve2/open-math-agents/pull/403124) contains one subproblem proof and two reductions.

## Earlier releases

| Result | What is verified | Downloads |
|---|---|---|
| [P-0117 · Primes in almost all short intervals](results/prime-gap-density) | A finite gap count and a Mathlib-only implication from a second-moment bound. The linked proof uses a third-party RH development | [ZIP](https://github.com/CherryRum/math-results/releases/download/p0117-v1.0.0/P0117-Lean.zip) · [Lean 4.33.1](results/prime-gap-density/lean-4.33.1) · [Lean 4.36.0](results/prime-gap-density/full-4.36.0) · [Website files](results/prime-gap-density/oma) |
| [Prime widths of occupied intervals between consecutive squares](results/prime-square-intervals) | Infinitely many contributing primes in A111252, a corresponding result for A111213, and simultaneous translates in fixed reduced residue classes | [Note](results/prime-square-intervals/paper/Hilliard-EN.pdf) · [Full Lean 4.36.0 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/Hilliard-Lean-4.36.0.zip) |

### A111252 in one Lean file

The [dyadic proof](results/prime-width-dyadic) includes the exceptional-set estimate and finishes with a three-band Chebyshev argument. Each standalone ZIP contains one **unconditional** proof importing only Mathlib, a pinned dependency manifest, a checker and a replay log.

* [Lean 4.33.1 standalone](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.33.1.zip) · [Lean 4.36.0 standalone](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.36.0.zip)
* [OMA format, Lean 4.33.1](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-OMA-4.33.1.zip) · [Local checks and limits](results/prime-width-dyadic/oma)

The earlier [4.33.1 reduction](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/A111252-Reduction-4.33.1.zip) is retained for comparison. It assumes a long-block estimate. The broader 4.36.0 project above remains available for the results about translates and arithmetic progressions.

## Reading and citing a result

For a stable reference use the result title, author, release tag and the [release URL](https://github.com/CherryRum/math-results/releases). Each result records the software versions, its dependencies, the precise statements checked in Lean, and its mathematical background. Kernel checks address formal correctness. Historical priority and peer review are separate questions.

Only selected results are published here. Individual components retain their own licenses and attribution. See the notice in each result directory.
