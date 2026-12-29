# Prime gaps and least prime factors

**Yulin Liu** · [中文说明](README.zh-CN.md)

This Lean 4.36.0 archive separates three catalogue applications from their analytic inputs. The [Mathlib file](GapConsequences.lean) proves six implications. [UnderRH.lean](UnderRH.lean) supplies the inputs assuming the Riemann hypothesis. [Linked.lean](Linked.lean) uses an external development containing an RH proof term. There is no claim of priority for the results or of an independent proof of RH.

## The three targets

Let $p_0=2$, let $p_n$ be the prime of index $n$, and put $g_n=p_{n+1}-p_n$ and $M(N)=\sum_{n<N}g_n^2$.

1. [Erdős 233, fourth-logarithm variant](https://lefttosolve.com/p/Erdos233.erdos_233.variants.upper_bound_unconditional). The analytic estimate says that for each fixed $B>7/12$, eventually $M(N)<BN(\log N)^4$. Taking $B=1$ proves $M(N)=O(N(\log N)^4)$. The threshold may depend on $B$. The [main question](https://lefttosolve.com/p/Erdos233.erdos_233) asks for two logarithmic factors and remains outside this result.
2. [Baker–Harman–Pintz exponent](https://lefttosolve.com/p/CramerConjecture.cramer_conjecture.variants.baker_harman_pintz). For any fixed $a>1/2$, the fourth-logarithm estimate implies $g_n\le p_n^a$ for all sufficiently large $n$. Indeed $n<p_n$, so $g_n^2\le M(p_n)$. With $\delta=2a-1>0$, $M(N)=o(N^{1+\delta})$ suffices. Taking $a=0.525$ gives the catalogue bound. This formal derivation uses a strong moment estimate. It does not formalize the original method of Baker, Harman and Pintz or the full Cramér conjecture.
3. [Erdős 462](https://lefttosolve.com/p/Erdos462.erdos_462). Write $S_C(x)$ for the sum of $\operatorname{minFac}(m)/m$ over composite integers $m>1$ in $[x,x+C\sqrt{x}(\log x)^2]$. The input says that for every $\varepsilon>0$, for all sufficiently large $C$, then for all sufficiently large real $x$, one has $|S_C(x)-4C|\le\varepsilon\sqrt C$. Take $\varepsilon=1$ and $C\ge 1$ to get $S_C(x)\ge3C$. Adding the omitted terms only increases the sum. Restricting to integer starts proves the target, with $c=3C$. The order of quantifiers matters. The threshold in $x$ can depend on $C$.

The [P-0117 archive](https://github.com/CherryRum/math-results/tree/p0117-v1.0.0/results/prime-gap-density) also uses the fourth-logarithm estimate to establish a density-zero conclusion. The least-prime-factor argument has a separate analytic input.

## Verification

- **Mathlib only.** From this directory run the commands below with Git and elan installed. The pinned Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [standalone check](standalone.log) replays 18,213 reachable declarations from the six implications in an empty kernel and compares each declaration to the original. The script excludes both the RH statement and the RH proof from those dependencies.

```sh
lake exe cache get
sh check.sh
```

- **Full development.** For a separate download, extract [P0117-Lean.zip](https://github.com/CherryRum/math-results/releases/download/p0117-v1.0.0/P0117-Lean.zip) into a directory named `p0117`. In a checkout of the full results repository, omit the `--p0117 p0117` option to use the sibling `prime-gap-density` directory. Use Python 3.9 or newer, curl, elan and Git with partial-clone support. The command downloads public sources and runs Lean and Lake. Review the source files first and use an isolated build directory with space for a complete Mathlib cache. The working directory is retained for inspection.

```sh
python3 verify.py --work "$(mktemp -d)" --p0117 p0117
```

Add `--sources-only` to reconstruct the source tree without invoking Lean, or `--audit-only` to skip the final empty-kernel replay of the full development. Use a new directory for each run. The [source check](sources.log) records the 803 GRH sources and 200 modules of the P-0117 project plus 567 modules for the least-prime-factor argument. Each of these 1,570 sources matched the local development byte-for-byte, excluding Mathlib and its packages from the count.

The [full check](full-audit.log) records strict compilation of all three application files, with cached dependency objects, followed by a transitive dependency audit of 13 targets covering 222,819 declarations. It checks the RH proof dependency separately for each conclusion. Only `propext`, `Classical.choice` and `Quot.sound` are permitted as axioms. The recorded full check used `--audit` in the Lean driver. Only the standalone part was replayed in an empty kernel for this archive. The full build from a clean cache has not been tested end-to-end.

## Attribution

The [inventory](deps/modules.json) lists each additional module with its origin, source path and SHA-256 digest. It doubles as the build order. The 292 entries marked `ga` are read from [goldbach-proofs at 612ea94](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/612ea94b64c1acaa55b4b4597ef4699a65b6a1f6/lean), including the AnalyticNumberTheory-Lean migration. The 33 marked `square` also appeared in the [prime-width archive](https://github.com/CherryRum/math-results/tree/squares-v1.0.0/results/prime-square-intervals). The remaining 242 files come from the author's local development based on goldbach-proofs. The 275 bundled module sources are unchanged from those inputs. See [licenses](licenses/) and the [P-0117 dependency notices](https://github.com/CherryRum/math-results/blob/p0117-v1.0.0/results/prime-gap-density/full-4.36.0/deps/README.md) for the external analytic work by Meng Tong and collaborators, Anthropic's Zeta23 and the RH development credited to Levent Alpöge with Claude.

Target statements and the prime-gap definition follow the [Formal Conjectures project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), copyright 2026 The Formal Conjectures Authors, [Apache 2.0](licenses/LICENSE.goldbach-local). The three declarations in Linked.lean match the corresponding Left to Solve Lean statements. No catalogue placeholders are imported. OpenAI Codex assisted with the mathematics, Lean formalization, verification, packaging and writing. External works retain their respective licenses and credit.
