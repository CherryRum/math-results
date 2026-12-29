# Prime-labelled square intervals and paired runs of occupied rows

**Yulin Liu** · [中文说明](README.zh-CN.md) · [Lean verification](verification.log)

A row $k$ is the open interval $(k^2,(k+1)^2)$. Call it occupied if it contains a prime. Its width is $2k+1$. This supplement reuses the [Lean 4.36.0 A111252 source](https://github.com/CherryRum/math-results/blob/squares-v1.1.0/results/prime-width-dyadic/lean-4.36.0/A111252.lean). All statements below have proofs without an RH input.

## Two growing runs attached to the same prime

Fix a positive modulus $m$ and a reduced residue $a$. Let $D(N)$ be the number of primes $p$ in $(2N,4N]$ with $p\equiv a\bmod m$ such that for **every** integer $0\le d\le\lfloor N^{1/5}\rfloor$, both rows $\lfloor p/2\rfloor+d$ and $p+d$ are occupied. [PairRows.density](PairRows.lean#L285) proves

$$
\lim_{N\to\infty}\frac{D(N)\log N}{N}=\frac2{\varphi(m)}.
$$

The analytic estimate bounds the number of unoccupied rows in $[N,2N)$ by $N^{0.79}$ eventually. Two dyadic blocks cover $[N,3N)$. For each shift a failed row is charged to at most one candidate prime, as all the candidate primes are odd for large $N$. The same argument works at scale $2N$. Taking a union over the shifts costs $O(N^{0.99})$, which is $o(N/\log N)$. The use of the dyadic estimate increases the shift range from $N^{1/10000}$ in the earlier argument to $N^{1/5}$ here.

[PairRows.strong](PairRows.lean#L317) gives a consequence about consecutive primes. For every fixed integer $K\ge0$, infinitely many indices $i$ satisfy all three properties below, with $p_0=2$.

* At least $K$ primes lie strictly between $p_i^2$ and $p_{i+1}^2$.
* $p_i\equiv1\bmod K!$.
* The two rows above are occupied for every $0\le d\le K$, with $p=p_i$.

Indeed, $p_i+d$ is divisible by $d+1$ for $1\le d<K$, so the next prime is at least $p_i+K$. The first $K$ occupied rows then yield distinct witnesses. Taking $K=4$ gives a Brocard-type statement for infinitely many pairs. A bound for every consecutive pair and Legendre's conjecture are outside the scope of this argument.

## Nearest squares with a prime-width restriction

For a prime $p$ write $k=\lfloor\sqrt p\rfloor$ and

$$
D_p=\frac{\min(p-k^2,(k+1)^2-p)}{\sqrt p}.
$$

[Nearest.restricted](Applications.lean#L501) proves that the accumulation set of $D_p$ is $[0,1]$ even if $2k+1$ must also be prime. The ordinary limit does not exist. Over all primes the lower and upper limits are 0 and 1. See [A047972](https://oeis.org/A047972) and the [earlier refutation of convergence to 1](https://github.com/lefttosolve2/open-math-agents/pull/65549).

[Nearest.uniform_count](Applications.lean#L595) gives one threshold for all centers. Fix $0<\varepsilon\le1$. For every sufficiently large integer $X$, simultaneously for every $t\in[0,1]$, at least $\varepsilon X/(54\log^2 X)$ primes $p\le X$ have prime width and satisfy $|D_p-t|<\varepsilon$. [RichLabels.quantitative](Applications.lean#L264) gives $X/(9\log^2 X)$ as a lower bound when the distance condition is removed. These count primes, including distinct primes from the same row. They give neither an effective threshold nor an equidistribution theorem.

## Short windows and half-rows

For fixed relative tolerance $\eta>0$ and sufficiently large $N$, [HalfRows.three_intervals](Applications.lean#L1216) gives at most $N^{0.79}$ indices $N\le n<2N$ where any of the following counts differs from its main term by more than $\eta$ times that term.

| Count | Range | Main term |
|---|---|---|
| [A069160](https://oeis.org/A069160) | $n^2<p<n^2+\#\{q<n:q\text{ prime}\}$ | $n/(2\log^2 n)$ |
| [A089610](https://oeis.org/A089610) | $n^2<p\le n^2+n$ | $n/(2\log n)$ |
| [A094189](https://oeis.org/A094189) at $n+1$ | $n^2+n<p<(n+1)^2$ for large $n$ | $n/(2\log n)$ |

[HalfRows.four_bisections](Applications.lean#L1242) bounds simultaneous failures for both halves of the rows $2m$ and $2m+1$ by $(2N)^{0.79}$ for $N\le m<2N$. A159802 and A159803 use index $m$. A159804 and A159805 use $m+1$.

For the A089610 count $a(n)$, [HilliardMonotone.log_window](Applications.lean#L851) locates an $n$ with $a(n+1)\le a(n)$ in $[N,N+N/\log^r N)$ for each fixed positive integer $r$ and all sufficiently large $N$. The [strict-increase question](https://lefttosolve.com/p/oeis-a089610) is distinct from positivity at every index. The latter is not claimed here.

## Verification and provenance

In a checkout, run `lake exe cache get` in the sibling `prime-width-dyadic/lean-4.36.0` directory. Then run `sh check.sh` here. For a separate download, extract [A111252-Standalone-4.36.0.zip](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.36.0.zip) and run the following in this supplement, replacing the path with the extracted directory. Use Git, elan, Python 3 and a Unix shell.

```sh
base=/path/to/extracted/A111252
(cd "$base" && lake exe cache get)
sh check.sh "$base"
```

[The script](check.sh) checks the version and source digest, then compiles the single base file, both extension modules and runs [the audit](Replay.lean) with an empty-kernel replay. Add `--audit` following the directory argument to skip the replay. The [recorded run](verification.log) reused the previously compiled A111252 module after a byte-for-byte source comparison and recompiled both extension files with warnings treated as errors. It audited 30 targets and 83,061 reachable declarations. All 83,061 declarations were then replayed in an empty kernel and compared to their originals. The checker excludes the catalogue answer, either form of RH dependency, and native reduction axioms, and permits only `propext`, `Classical.choice` and `Quot.sound` as axioms.

The proof texts draw on Yulin Liu's local work on prime labels, square counts, paired rows and half-intervals. OpenAI Codex assisted with proofs, adaptation, verification and writing. The underlying analytic sources and third-party credits are recorded in the [existing release](https://github.com/CherryRum/math-results/blob/squares-v1.1.0/results/prime-width-dyadic/NOTICE.md). This archive contains only the supplement. No claim of priority or independent peer review is made.
