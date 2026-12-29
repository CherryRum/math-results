# Prime widths between consecutive squares via a dyadic exceptional set

**Yulin Liu** · Independent researcher · [中文](README.zh-CN.md) · [Release and ZIP files](https://github.com/CherryRum/math-results/releases/tag/squares-v1.1.0)

There are infinitely many primes $p$ for which the consecutive squares surrounding $p$ have prime difference. For instance, $25 < 29 < 36$ and $36-25=11$. This is the infinitude question for [OEIS A111252](https://oeis.org/A111252). The theorem permits empty intervals. Legendre’s conjecture would rule out all of them.

Both standalone versions contain the **unconditional** proof in one Lean file. The only import is Mathlib. Choose the version matching your toolchain. The OMA directory holds a separate rendering for local statement comparison.

| Source in this repository | Purpose |
|---|---|
| [Lean 4.33.1](lean-4.33.1/A111252.lean) | Complete proof on the older Mathlib revision, including compatibility lemmas. |
| [Lean 4.36.0](lean-4.36.0/A111252.lean) | Same argument on the development toolchain. |
| [OMA format](oma/proofs/oeis-a111252.lean) | Uses the upstream statement module instead of declaring the predicate inline. See the [local comparison](oma/README.md). |

The ZIPs contain one of these three variants each. The two standalone ZIPs put the source, verification driver and Lake files together at the archive root. All three include the shared notes, attribution and input checksums.

## Why three bands suffice

Write $I_k=(k^2,(k+1)^2)$ and let $E(N)$ count indices $N\le k<2N$ for which $I_k$ contains no prime. The analytic part, ending with **LocalLegendre.Hybrid.square_gap_bound**, proves for all sufficiently large natural numbers $N$ that

$$
E(N) \le N^{79/100}.
$$

This is the only analytic input to **PrimeBand.infinite_of_dyadic** beyond Mathlib. It is proved earlier in the same file. The argument does not need a numerical value of the eventual threshold.

Suppose all contributing primes are bounded by $B$. For $n>B$ and $n\ge2$, each prime $q$ in $(2n,4n]$ is odd. It determines a different index $k=(q-1)/2$ in $[n,2n)$. If $I_k$ contained a prime, that prime would exceed $B$ and its surrounding gap would equal $q$. Hence **PrimeBand.inject** gives

$$
\pi(4n)-\pi(2n) \le E(n).
$$

For sufficiently large $n$, the right side times $\log n$ is at most $n\log 2/8$, since $\log n/n^{21/100}$ tends to zero. Take $n=N,2N,4N$ and use $\log N\le\log n$. Adding the three inequalities gives

$$
(\pi(16N)-\pi(2N))\log N \le \tfrac78 N\log 2.
$$

Chebyshev's estimates, combined in **PrimeBand.wide**, give $\pi(2N)\log N\le 6N\log 2$ and $2\pi(16N)\log N\ge15N\log 2$. The same difference is therefore at least $\tfrac32 N\log 2$. This contradicts the upper bound. **OMA.solution** applies this argument to the proved exceptional-set estimate.

## Verification

Use Git, elan and a shell on macOS or Linux. From a standalone ZIP root or either version subdirectory, run

```sh
lake exe cache get
sh check.sh
```

The bundled lake-manifest.json pins the Mathlib revision and its dependencies. MAP.tsv gives the first line of each source block in the standalone proof. The full Mathlib cache can occupy several gigabytes. The proof is a single source file of about 1.9 MB. The external checker is stored as **Replay.lean.in** and runs from a fresh temporary directory after compilation. It traverses the dependencies of **OMA.solution**, checks the allowed axioms and required intermediate declarations, and replays that closure in an empty kernel environment. Every replayed declaration is compared to its original. The local runs record the result in **verification.log**. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The checker rejects uses of either OMA main theorem. It also checks that the earlier long-block theorem and the specified Guth–Maynard large-values theorem are absent.

Lean may print three informational suggestions to use `ring_nf`. They concern intermediate tactic steps. Subsequent tactics close the remaining goals. The decisive checks are a zero exit status and the final message confirming replay and declaration comparison. The bundled verification log records the compiler version, compilation success and checker output.

## Prior work and scope

[Bazzanella's 2000 estimate](https://doi.org/10.1007/s000130050469), recalled on [p. 159 of his 2004 paper](https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/07.pdf#page=1), is already sufficient for infinitude. A [public note dated 17 November 2026](https://github.com/globalskymail-ctrl/oeis-proofs/blob/cfaefe77cc3bb55a51733e2ecf9ea90518cb811b/A111252.pdf) states this result explicitly. The present contribution is a Lean formalization, a short final counting argument and a reproducible port. No claim of first proof, independent review or acceptance by Left to Solve is made. [The earlier release](https://github.com/CherryRum/math-results/releases/tag/squares-v1.0.0) retains the more general statements on translates and reduced residue classes. See [NOTICE.md](NOTICE.md) for the roles of upstream work and AI assistance.
