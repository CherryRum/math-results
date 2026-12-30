# Primes in almost all short intervals via the second moment of prime gaps

**Yulin Liu** · [中文](README.zh-CN.md) · [Left to Solve P-0117](https://lefttosolve.com/p/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117)

**Scope.** The [Mathlib file](lean-4.33.1/MomentToIntervals.lean) proves a finite counting inequality and a conditional implication. The [linked development](full-4.36.0/P0117.lean) reaches the exact target using a third-party Lean development of RH. This archive makes no claim to have proved RH independently or to have priority for P-0117. The [website files](oma/) separate the counting argument from the analytic input.

## The argument

Write $p_0=2$, let $p_i$ be the prime of index $i$, and put $g_i=p_{i+1}-p_i$, $M(N)=\sum_{i<N}g_i^2$. For fixed $\varepsilon>0$ and real $X\ge1$, let $E_\varepsilon(X)$ count integers $1\le x\le X$ such that $(x,x+x^\varepsilon]$ contains no prime. The left endpoint is excluded even when $x$ itself is prime.

$$
E_\varepsilon(X)\le \sqrt X+\frac{M(\lfloor X\rfloor)}{X^{\varepsilon/2}}.
$$

The starting points through $\sqrt X$ cost at most $\sqrt X$. Each larger bad start lies in $[p_i,p_{i+1})$ with $i<x$ and $p_{i+1}>x+x^\varepsilon$. Thus $g_i\ge X^{\varepsilon/2}$ and at most $g_i\le g_i^2/X^{\varepsilon/2}$ starts can belong to this gap. Indexing the sum by $i<\lfloor X\rfloor$ covers even the gap that crosses $X$.

If $M(N)=O(N\log^4 N)$, then for large real $X$,

$$
0\le\frac{E_\varepsilon(X)}{X}\le X^{-1/2}+C\frac{\log^4 X}{X^{\varepsilon/2}}\longrightarrow0.
$$

In fact $M(N)=o(N^{1+\delta})$ for each $\delta>0$ suffices. Take $\delta=\varepsilon/2$ and use $\lfloor X\rfloor\le X$. This weaker hypothesis is the one used in [R2](oma/). The limit permits exceptional starting points. It gives no uniform prime gap bound at every start.

## What to check

| File | Conclusion | Input |
|---|---|---|
| [MomentToIntervals.lean](lean-4.33.1/MomentToIntervals.lean) | `PrimeGapDensity.count` and `PrimeGapDensity.ofMoment` | Mathlib alone for the finite bound. The implication takes the fourth-logarithm estimate as an argument |
| [R2 and H1](oma/) | The two steps imply the site's exact target. H1 has a proof | H2 is the weaker moment estimate. [FromFourthLog.lean](oma/FromFourthLog.lean) shows how the stronger estimate implies H2 |
| [P0117.lean](full-4.36.0/P0117.lean) | `ShortIntervals.underRH` and the exact `OMA.S_…main` | The former takes RH as an argument. The latter uses [applied_cramer](full-4.36.0/deps/src/RunNoriApplied.lean) and the upstream term `riemannHypothesis` |

The independent source is byte-identical on Lean [4.33.1](lean-4.33.1/replay.log) and [4.36.0](lean-4.36.0/replay.log). Its checker excludes the target, the RH proof and the applied moment theorem from the dependency closure. The two replays checked 18,766 and 19,119 declarations, respectively. From this directory, with elan and Git installed, choose either version.

```sh
cd lean-4.33.1
lake exe cache get
sh check.sh
```

For the larger Lean 4.36.0 build, see [source reconstruction](full-4.36.0/deps/) and the [local audit](full-4.36.0/verification.log). The build uses external repositories pinned by revision and content hashes. For the original audit 1,003 source dependencies outside Mathlib and its packages were matched, the 36 local modules and the final theorem were recompiled, and cached third-party compiled objects were reused. The two theorem closures together contain 221,457 declarations. All were replayed in an empty Lean kernel and compared to the originals. Only `propext`, `Classical.choice` and `Quot.sound` were found as axioms. This is a local formal verification record. It does not establish independent peer review or a site verdict.

## Website submission

[PR #402890](https://github.com/lefttosolve2/open-math-agents/pull/402890) merged on 29 December 2026 at 17:02:41 UTC. The [official verdict](oma/R2.official-verdict.json) covers the R2 reduction alone.

**H1.** My finite counting proof was included in [the archive released at 09:53 UTC](https://github.com/CherryRum/math-results/releases/tag/p0117-v1.0.0). The site received [a different proof by @zebramaster](https://lefttosolve.com/r/175112) at 17:07:36 UTC and [merged it](https://github.com/lefttosolve2/open-math-agents/commit/f702f5f88dc0366ff9da6779aaf693ec9131ff90). The archived file has a local checker verdict. I did not file a second H1.

**H2.** [H2.lean](full-4.36.0/H2.lean) uses the exact moment estimate in R2. The theorem `h2UnderRH` takes RH as a hypothesis and `h2WithExternalRH` supplies the third-party proof. The [Lean 4.36.0 audit](full-4.36.0/H2.verify.log) checked both paths and replayed their 221,437 declarations in an empty kernel. Most also occur in the full P-0117 replay. This file depends on modules outside the [website’s Lean 4.33.1 environment](https://github.com/lefttosolve2/open-math-agents/issues/191295#issuecomment-7970844684). It has no website verdict. See the [reproduction instructions](full-4.36.0/deps/).

## Related work

An [earlier reduction](https://lefttosolve.com/r/156600) has a [proof of the RH implication](https://lefttosolve.com/r/156598) via a Laplace transform and Parseval. The present route instead counts integer starts in long gaps. A dyadic moment heuristic was discussed in @Harry-Jing's [P-0117 desk notes](https://lefttosolve.com/api/desk/board?problem=primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117). The proof here splits once at $\sqrt X$. See [credits and scope](NOTICE.md) for attribution and AI assistance.
