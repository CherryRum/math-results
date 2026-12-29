# Fractional certificates for Grimm's prime matchings

**Yulin Liu** · [中文](README.zh-CN.md) · Lean 4.36.0 · [Proof](proofs/Grimm.lean) · [Verification log](verification.log)

[Grimm's conjecture](https://lefttosolve.com/p/Grimm.grimm_conjecture) asks whether each integer in a run of consecutive composites can be assigned a different prime divisor. The main [finite theorem](proofs/Grimm.lean#L221) gives a sufficient condition for such an assignment. It applies to any positive starting integer and any finite run length. It remains to show that every run of composites [meets the condition after some round](proofs/Grimm.lean#L240).

## The criterion

Give row $i$ the set $A_i$ of distinct prime factors of $a+i$. Starting with all rows, delete simultaneously every row with a prime factor that occurs in no other current row. Repeat any finite number of times, possibly zero. On the surviving set $T$, split one unit from each remaining prime equally among its incident rows. Write

$$
d_T(p)=\#\{j\in T:p\in A_j\},\qquad w_T(i)=\sum_{p\in A_i}\frac{1}{d_T(p)}.
$$

$$
D(T)=\sum_{i\in T}\max(1-w_T(i),0).
$$

**If $D(T)<1$, the original run has a matching.** For any $S\subseteq T$, the rows of $S$ receive a combined weight at most $\lvert\bigcup_{i\in S} A_i\rvert$. Their combined shortfall is at most $D(T)$. Therefore

$$
|S|\le \left|\bigcup_{i\in S} A_i\right| + D(T)
<\left|\bigcup_{i\in S} A_i\right|+1.
$$

Both cardinalities are integers. This proves [Hall's inequalities on the surviving set](proofs/Grimm.lean#L174). A [minimal violating set](proofs/Grimm.lean#L50) in the original family would have no private prime, since removing its owner would leave a smaller violating set. Such a set would survive every deletion round, a contradiction.

The [pointwise test](proofs/Grimm.lean#L150) requires every remaining weight to be at least one. Two [abstract examples](proofs/Grimm.lean#L250) illustrate the gain and its limit. For rows $\{2\},\{2,3,5\},\{3,5\}$ the first row receives only $1/2$, yet the total shortfall is $1/2$. At the boundary, two rows both equal to $\{2\}$ have shortfall exactly one and fail Hall's inequality. These examples concern arbitrary finite incidence families. They make no claim of sharpness restricted to consecutive composite integers.

Lean also checks explicit prime assignments on [524 through 540](proofs/Grimm.lean#L271) and [11,744 through 11,776](proofs/Grimm.lean#L311). These checks cover only the two displayed runs.

## Verification

With Git, elan and Python 3.9 or later installed on Linux or macOS, run these commands in this directory.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

To reuse a Lake project with [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), run the following in place of the last two commands.

```sh
python3 verify.py /absolute/path/to/lake/project
```

The script checks the Mathlib revision and compiles the local sources in a temporary directory. Use `--jobs 1` to limit parallel builds.

The [replay script](proofs/ReplayGrimm.lean) checked 12 targets. It replayed 8,243 declarations in a fresh Lean kernel and compared each with the original. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The audit excludes `sorryAx`, native decision certificates and the Riemann hypothesis.

## Sources and acknowledgments

The underlying Hall reduction, private-factor deletion, pointwise weight bound and two explicit assignments come from the author's local `MorePrimeProjects.lean`. The present file isolates the Grimm material and adds the total shortfall bound, its application after deletion and the two boundary examples. It uses the [finite Hall theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Finite.lean) by Alena Gusakov, Bhavik Mehta and Kyle Miller.

The checker adapts RunTulsiReplay from the author’s local version of [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). The archive documents formal verification and makes no claim of priority or peer review.

OpenAI Codex assisted with mathematical development, Lean formalization, verification and editing.
