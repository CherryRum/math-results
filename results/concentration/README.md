# The concentration of sums of reciprocal prime powers

**Yulin Liu** · 30 December 2026 · [中文](README.zh-CN.md) · [Paper](paper/Concentration.pdf) · [LaTeX](paper/Concentration.tex) · [Verification log](logs/verification.log)

For a real exponent $k>0$, put $S_k(n)=\sum_{p\mid n}p^{-k}$, counting each prime once. Where should a short closed interval be placed to capture as much of the limiting distribution as possible?

## A finite theorem verified in Lean

Give every prime $p$ a positive real weight $a_p$, strictly decreasing with $p$. Suppose every member of a finite family $\mathcal F$ of distinct finite prime sets has the same sum $\sum_{p\in E} a_p=t$. Then

$$
\boxed{\displaystyle
t\notin\{0,a_2\}\quad\Longrightarrow\quad
\sum_{E\in\mathcal F}\prod_{p\in E}\frac{1}{p-1}\le\frac{79}{80}.}
$$

This is [full_weight_bound](proofs/FullWeights.lean). No spacing hypothesis on the weights is imposed. The empty set at zero and the singleton $\{2\}$ at $a_2$ each have weight one. We make no optimality claim for $79/80$. The [odd-prime argument](proofs/OddWeights.lean) removes the least prime from a representation. Omitting the composite number nine from a telescoping sum yields the strict gap below one.

## Results of the research draft

Let $B_p$ be independent with $\Pr(B_p=1)=1/p$ and $\Pr(B_p=0)=1-1/p$. Write $Z_k=\sum_p B_p p^{-k}$ and $Q_k(\varepsilon)=\sup_x\Pr(x\le Z_k\le x+\varepsilon)$. The [paper](paper/Concentration.pdf) gives a proof for independent review of the following assertions.

* For fixed $k>0$, $Q_k(\varepsilon)\sim k e^{-\gamma}m(k)/\log(1/\varepsilon)$. The excess $m(k)-1$ is the sum of the weights $\prod_{p\in E}1/(p-1)$ over all finite odd-prime sets satisfying $\sum_{p\in E}(2/p)^k=1$.
* There is a unique $\kappa_*\in(7/4,2)$ satisfying $\sum_{p>2}(2/p)^{\kappa_*}=1$. The exceptional exponents with $m(k)>1$ form a countable dense subset of $(0,\kappa_*)$ and there are none outside it. For every fixed $\eta>0$, only finitely many exponents have $m(k)\ge1+\eta$. The total variation of $m$ is infinite on each nondegenerate subinterval below $\kappa_*$. Its $r$-variation is finite for all $r>1$.
* For $k\ge\kappa_*$ there are exactly two maximising closed intervals of each sufficiently small length $\varepsilon$, with starting points $0$ and $2^{-k}$. For $0<k<\kappa_*$ the interval at zero loses strictly and every maximiser contains $2^{-k}$. The argument does not identify the exact maximising left endpoint throughout this latter range.

For example, at the root of $2^{-k}=3^{-k}+5^{-k}$, the representation $\{3,5\}$ alone adds $1/8$ to the coefficient. The [Lean proof](proofs/Roots.lean) verifies existence of this root in $(1,2)$. It is distinct from the critical exponent.

## Companion arguments

| Note | Scope |
|---|---|
| [Real exponents](notes/RealExponents.md) | Uniform isolation of a finite set of sums and the concentration constant |
| [Weights](notes/Heights.md) | The two exceptional levels and a uniform truncation bound |
| [Divisor exchange](notes/Exchange.md) | A rational-centre error bound, giving $0<Q_1(\varepsilon)-\Pr(Z_1\le\varepsilon)\ll\sqrt{\varepsilon}$ when combined with the paper |
| [Lower endpoint](notes/Tail.md) | Poisson approximation, coefficient recursion and expansion to any fixed order |

[Erdős and Kátai](https://acta.bibl.u-szeged.hu/14725/1/math_041_fasc_003_004_295-305.pdf#page=3) give a general estimate for the order of concentration. [Toulmonde's work](https://www.impan.pl/shop/en/publication/transaction/download/product/83896#page=4) on the totient distribution is a close precedent. In particular the $k=1$ expansion at zero is also a consequence of [earlier work at the endpoint](https://doi.org/10.1142/S1793042109001414). We have not established priority.

## Formal scope and reproduction

Lean checks the finite weight theorem above, the [selection gap for integer exponents](proofs/Gap.lean), [certified prime sums and conditional tail reductions](proofs/Critical.lean), [strict approximation](proofs/Greedy.lean), [crossings](proofs/Roots.lean), and the interval comparison under explicit hypotheses in [Location](proofs/Location.lean) and [Classification](proofs/Classification.lean). It also checks [exact denominators](proofs/Separation.lean), [finite weights](proofs/Mass.lean), [recovery](proofs/Recovery.lean), [simultaneous deletion](proofs/AllDivisors.lean) and [divisor exchange](proofs/Exchange.lean).

Nagura's prime-interval theorem is an explicit input to the tail coverage reduction. The probability estimates, limit passages and variation results are paper arguments. None of the three main theorems in the PDF has a complete end-to-end Lean proof yet. OpenAI Codex assisted with research, writing and formalisation.

Lean 4.36.0 compiled 13 proof modules. The empty-kernel replay compared 20,520 declarations for 83 targets. Only propext, Classical.choice and Quot.sound were used. No assumption on zeta zeros, added axioms or native reduction enters the proofs.

Run the following commands from this directory with Git and elan installed.

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
bash verify.sh
~~~

To reuse an existing Lake project pinned to the same Mathlib revision, replace the last two commands by

~~~sh
bash verify.sh /absolute/path/to/project
~~~

The [checker](proofs/Replay.lean) adapts the [previous release](https://github.com/CherryRum/math-results/tree/studies-v1.3.0/results/prime-reciprocals) and RunTulsiReplay. See the [upstream licence](LICENSE.goldbach-local).
