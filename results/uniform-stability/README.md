# Uniform stability from exterior positive mass

Yulin Liu · [中文](README.zh-CN.md) · [Five-page note](paper/Uniform.pdf) · [Offline calculator](https://github.com/CherryRum/math-results/releases/download/studies-v1.6.0/calculator.html) · [Lean archive](https://github.com/CherryRum/math-results/releases/download/studies-v1.6.0/Uniform-Lean-4.36.0.zip)

For a signed bandlimited signal of integral one, how much pointwise error can a small excess of exterior positive mass hide? At radius $1/4$ the minimum mass is $1/2$. A guaranteed upper bound of $0.500001$ implies a uniform error of at most $0.012317678158$ relative to the minimizing signal. [Lean checks this implication](Tight.lean), including points between readings.

In an ideal two-sided filter, a disturbance supported outside the central interval with values between zero and one causes the greatest upward shift at the origin when it selects precisely the positive values of the reflected impulse response. This worst upward shift is the exterior positive mass. Bipolar inputs and causal implementations require different models.

## Statement

Let $f$ be continuous, real and integrable with integral one and decay $O(|x|^{-b})$ for some $b>1$. Use the Fourier phase $-2\pi ixt$ and assume $\widehat f(t)=0$ for $|t|\ge1$. Evenness is unnecessary. For $0<d<1/2$ write

$$
s=\sin(2\pi d),\quad E_d(f)=\int_{|x|>d}\max(f(x),0)\,dx,\quad
g_d(x)=\frac{d[\cos(2\pi d)-\cos(2\pi x)]}{\pi s(x^2-d^2)}.
$$

The continuous values of $g_d$ at $\pm d$ are one. Its exterior mass $1-2d$ is minimal. For any $U\ge E_d(f)$, put $D=U-(1-2d)$. By [directStability](proofs/DirectBound.lean),

$$
\varepsilon=\frac{6\pi D+\sqrt{(6\pi D)^2+12\pi sD}}{s^2},\qquad
\|\widehat f-\widehat g_d\|_\infty\le\varepsilon,\quad
\|f-g_d\|_\infty\le 2\varepsilon .
$$

In particular equality in the mass bound forces $f=g_d$. For a given positive tolerance, [uniformStability](proofs/Stability.lean) gives the sufficient test $D\le\varepsilon^2s^3/[12\pi(1+s\varepsilon)]$. The bound deteriorates near the endpoints of the radius range. No optimality of these constants is asserted.

Periodization leaves two Fourier modes. Averaging on both sides of each of $d$ and $-d$ cancels the unknown central sample. A two-by-two system then recovers control at every frequency. Pages 2 and 3 give the proof.

## Using the calculator

Save the HTML file and open it locally. The default target gives the simple estimate $1/80$ in [Example.lean](Example.lean). The suggested tighter target gives the bound above. The input tolerance is spectral. The pointwise bound is twice that number. Use a proven upper bound including all numerical errors.

For midpoint data, partition each of $[-R,-d]$ and $[d,R]$ into $n$ equal cells of width $h=(R-d)/n$. Paste two columns, each ordered by increasing position. The absolute error of each reading must be at most $\delta$, and $f(x)\le A/x^2$ for $|x|>R$ with $A\ge0$. Write

$$
Q=h\sum_{i=0}^{n-1}\left[(y_i^-)_++(y_i^+)_+\right]+2nh\delta+2A/R .
$$

- With a global Lipschitz bound $L$, [sampledUpper](proofs/FromReadings.lean) gives $U=Q+nLh^2/2$.
- With the slope field blank, [slopeFreeUpper](proofs/SlopeFree.lean) uses the band constraint. Take $m=3.141593\,nh^2$ and use the rational lower bound $r$ for $s$ and allowance $b$ on page 4. The test seeks $\eta>0$ with $m\eta<b(\eta)$ and $Q+m(1/r+\eta)\le1-2d+b(\eta)$. Then $U=Q+m(1/r+\eta)$ is valid. The first inequality is essential to the argument on page 5.
- At fixed $R$ the terms $2(R-d)\delta$ and $2A/R$ are independent of $n$. Check these before collecting more readings. An inconclusive test does not establish excessive error. A bound below $1-2d$ contradicts the hypotheses.

**Planning a grid.** Select midpoint mode, leave the slope blank and set the radius, cutoff and tolerance before entering any readings. At $d=1/4$, $R=5/4$ and $\eta=\varepsilon=1/160$ the mesh inequality holds [exactly when each side has at least 19,069 cells](proofs/Planning.lean). This threshold concerns the first inequality for this test at the chosen tolerance. The test on measured mass remains separate.

The calculator compares fractions exactly and searches on a positive grid of step $10^{-12}$ within its numeric range. Plotting uses floating point. All computation stays on the device. The generated Lean example assumes $E_d(f)\le U$. The sampling results above justify this premise under their separate hypotheses. The interface cannot infer the band, normalization, tail or noise bounds from finite data.

## A local estimate without a band constraint

Suppose a real function is expected to change from negative to positive at $a$. On $[a-\rho,a+\rho]$ assume $|f(x)-f(a)|\le L|x-a|$, with $\rho>0$ and $L\ge0$. Let $w$ be nonnegative and integrable with $\int_{\mathbb R}w\le D$, bounding $f$ on the open left half and $-f$ on the open right half. For each $0<h\le\rho$, [contactBound and contactSqrt](proofs/Contact.lean) give

$$
|f(a)|\le \frac{D}{h}+\frac{Lh}{2},\qquad
|f(a)|\le\sqrt{2LD}+\frac{D}{\rho}.
$$

If $f(a)>0$, the slope bound forces a positive contribution on the left. The right side handles $f(a)<0$. These estimates control the value at the proposed crossing. A nearby zero would require further assumptions.

## Reproduction

Use Python 3.9 or later, Git, elan, Lean 4.36.0 and Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From this directory on macOS or Linux, reuse the dependencies of a matching Lake project with

    python3 verify.py /absolute/path/to/lake/project

For a fresh setup in the extracted archive, allow room for a substantial Mathlib cache and run

    lake exe cache get
    python3 verify.py

The archive contains the earlier modules under base. A repository checkout uses the sibling directory exterior-samples/proofs. The script compiles all project modules in a temporary directory with warnings treated as errors, checks the two generated examples, then runs [ReplayStability](proofs/ReplayStability.lean). The [verification log](logs/verification.log) records an empty-kernel replay and comparison of 53,623 declarations reachable from 32 targets. Only propext, Classical.choice and Quot.sound occur as axioms. The replay harness adapts goldbach-local/tools/legendre-certificates/RunTulsiReplay.lean. See [the upstream license](LICENSE.goldbach-local).

The calculator and filter interpretation are outside the Lean statements. To run the separate [software tests](logs/software.txt) with Node and compare the two example files, run

    node test-calculator.cjs
    node test-calculator.cjs --lean | cmp - Example.lean
    node test-calculator.cjs --tight | cmp - Tight.lean

## Context

The [previous note](https://github.com/CherryRum/math-results/releases/tag/studies-v1.5.0) treats prescribed Fourier samples. The present result fixes only the integral. The repeated-zero stability argument for several prescribed samples still awaits independent review. [Malykhin and Ryutin](https://www.mathnet.ru/eng/sm8332) and [Zhu, Section 8](https://hexagonmath.org/pdf/2701.00495v1#page=22) study concentration of absolute mass. Here the exterior integral charges only positive values.

This is a research draft with no priority claim. OpenAI Codex assisted with the arguments, formalization, literature searches, software and drafting.
