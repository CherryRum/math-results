# Counting signed Giuga congruences in long intervals

**Yulin Liu** · Research draft · 30 December 2026 · [中文](README.zh-CN.md) · [Paper](paper/SignedGiuga.pdf) · [LaTeX](paper/SignedGiuga.tex) · [Lean log](logs/replay.log)

**Verification status.** The Lean development proves the arithmetic reductions and several finite counting lemmas. The estimates in (2) and (3) of the draft remain subject to independent review. In particular the uniform estimate in Section 5 still requires verification as the degree grows.

## Two signs, one counting problem

Write $S(n)=\sum_{p\mid n}1/p$ with one term per distinct prime divisor. For $e\in\{1,-1\}$ let $W_e(x)$ count the composite integers $n\le x$ for which $S(n)-e/n$ is an integer.

For $e=1$ this includes $30$, since $1/2+1/3+1/5-1/30=1$. For $e=-1$ the integer value one gives the composite primary pseudoperfect numbers, for example $42$. The prime $2$ also satisfies the latter identity.

[Theorem 1.3 of Hexagon 2612.00263](https://hexagonmath.org/pdf/2612.00263v1#page=2) gives a square-root bound for both signs. [Grau and Sánchez Galán, Theorem 1](https://arxiv.org/pdf/2612.08266#page=2) obtain this bound for the weak Giuga condition. Stronger estimates in those papers impose additional conditions.

The draft proposes the following bound for some $c>0$.

$$
W_e(x)\ll \sqrt x\exp\left(-c[\log x\,(\log\log x)^2]^{1/3}\right).
$$

If established, it would imply convergence of the sum of $1/\sqrt n$ over each family. It leaves open both Giuga's primality conjecture and the infinitude question in [Erdős problem 313](https://www.erdosproblems.com/313).

## A common translation

Fix a divisor $d$ and a reference solution $dR$ of the same sign. Write another solution as $n=dqm$ with $q$ prime. Then $qm\equiv R\pmod d$ and $z=(dm-e)/q$ is a positive integer. We have

$$
(q+edR)z+e=d(m+eRz),\qquad m+eRz\equiv m(1+eqz)\equiv0\pmod d.
$$

Thus the same translated modular hyperbola contains all these points.

$$
(q+edR)z\equiv-e\pmod{d^2},\qquad 0<zq^2<2n.
$$

Two solutions sharing the divisor $dq$ differ by a multiple of $(dq)^2$. If $(dq)^2>Y$, each $q$ can yield at most one completion in $(X,X+Y]$. This allows a determinant argument from the author's work on Lehmer's totient congruence to count abscissas. The fixed-divisor bound also appears in [Yu's preprint](https://doi.org/10.5281/zenodo.24720979).

## What the Lean files check

* [Divisor](lean/Divisor.lean) and [Density](lean/Density.lean) establish squarefreeness, common cofactor residues and a divisor covering property.
* [Window](lean/Window.lean) and [Transfer](lean/Transfer.lean) give the lift, size restriction and a sufficient criterion for the determinant to vanish.
* [Recover](lean/Recover.lean) and [Counting](lean/Counting.lean) recover a missing factor, prove uniqueness and bound completions with a prescribed divisor.
* [Erdos](lean/Erdos.lean) proves that each solution pair $(m,P)$ in the [published definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/313.lean#L36) satisfies $m=\prod_{p\in P}p$ and $P$ is the set of prime factors of $m$. This identifies the relevant counting problem up to the prime exception.
* [InverseGraph](lean/ConjectureLab/LehmerTotient/InverseGraph.lean) and [PolynomialCenters](lean/ConjectureLab/LehmerTotient/PolynomialCenters.lean) supply finite determinant and polynomial divisibility estimates.

The construction and height of the auxiliary polynomials, elimination, uniformity in the two denominator cases, parameter comparisons and summation still rely on the paper argument. The immediate test is the bound $H^{1-1/400}$ for degree up to $32M$ in Section 5.

## Reproduction and attribution

Run these commands in this directory with Git and elan installed. The shell script compiles each of the fourteen modules and runs [the replay checker](lean/Replay.lean).

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
bash verify.sh
~~~

Alternatively run the first command followed by **bash verify.sh /absolute/path/to/project** with a Lake project at the pinned Mathlib revision. The replay checked 13,359 declarations for 34 targets under Lean 4.36.0, using only propext, Classical.choice and Quot.sound.

The graph and polynomial lemmas come from the author's conjecture-lab. The problem definition is from Formal Conjectures and the checker adapts RunTulsiReplay. See [the Formal Conjectures license](LICENSE.formal-conjectures) and [the checker license](LICENSE.goldbach-local). OpenAI Codex assisted with research, drafting and formalization. No claim of priority is made.
