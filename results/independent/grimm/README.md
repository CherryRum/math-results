# Fractional certificates for Grimm's prime matchings

**Yulin Liu** · Lean 4.36.0 · [Proof](proofs/Grimm.lean) · [Verification log](verification.log)

[Grimm's conjecture](https://lefttosolve.com/p/Grimm.grimm_conjecture) asks whether each integer in a run of consecutive composites can be assigned a different prime divisor. The main [finite theorem](proofs/Grimm.lean#L221) gives a sufficient condition for such an assignment. It applies to any positive starting integer and any finite run length. Whether every run of composites satisfies this condition remains unresolved here.

## The criterion

Give row $i$ the set $A_i$ of distinct prime factors of $a+i$. Starting with all rows, delete simultaneously every row with a prime factor that occurs in no other current row. Repeat any finite number of times, possibly zero. On the surviving set $T$, split one unit from each remaining prime equally among its incident rows. Write

$$
d_T(p)=\#\{j\in T:p\in A_j\},\qquad
w_T(i)=\sum_{p\in A_i}\frac{1}{d_T(p)},\qquad
D(T)=\sum_{i\in T}\max(1-w_T(i),0).
$$

**If $D(T)<1$, the original run has a matching.** For any $S\subseteq T$, the rows of $S$ receive a combined weight at most $\lvert\bigcup_{i\in S} A_i\rvert$. Their combined shortfall is at most $D(T)$. Therefore

$$
|S|\le \left|\bigcup_{i\in S} A_i\right| + D(T)
<\left|\bigcup_{i\in S} A_i\right|+1.
$$

Both cardinalities are integers. This proves [Hall's inequalities on the surviving set](proofs/Grimm.lean#L174). A [minimal violating set](proofs/Grimm.lean#L50) in the original family would have no private prime, since removing its owner would leave a smaller violating set. Such a set would survive every deletion round, a contradiction.

The older [pointwise test](proofs/Grimm.lean#L150) requires every remaining weight to be at least one. Two [abstract examples](proofs/Grimm.lean#L250) illustrate the gain and its limit. For rows $\{2\},\{2,3,5\},\{3,5\}$ the first row receives only $1/2$, yet the total shortfall is $1/2$. At the boundary, two rows both equal to $\{2\}$ have shortfall exactly one and fail Hall's inequality. These examples concern arbitrary finite incidence families. They make no claim of sharpness restricted to consecutive composite integers.

The file also checks explicit prime assignments on [524 through 540](proofs/Grimm.lean#L271) and [11,744 through 11,776](proofs/Grimm.lean#L311). No verification of an exhaustive numerical search is claimed.

## 中文要点

给每个整数列出它的不同素因子。某个数若有别的数都不用的素因子，就可以先把它移走。每轮同时移走所有这样的数，做任意多轮后，把每个剩余素因子的 1 分平均分给用到它的数。

原先要求每个数都分到至少 1 分。这里证明，只需把所有不足 1 分的部分相加，**总缺口严格小于 1** 就够了。因为任意一组数缺的素因子个数必为整数，差不到一个就不可能真的缺一个。一个最小的失败子集又必定能留到最后，所以这个判据对原区间有效。

一般集合中，总缺口为 $1/2$ 时有例子能通过新判据却通不过逐项判据。达到 1 时已有反例。两个例子均通过 Lean 内核计算。对连续合数，文件另给出两段具体的匹配。要用[该条件推出 Grimm 猜想](proofs/Grimm.lean#L240)，仍须证明每段连续合数都能在某轮后达到这个门槛。

## Reproduce the check

Use Git, Python 3.9 or later and elan on Linux or macOS. From this result directory run

```sh
lake exe cache get
python3 verify.py
```

To reuse an existing cache, run `python3 verify.py /absolute/path/to/lake/project`. The project must use [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The script checks the revision and uses only package paths. The local proof compiles in a temporary directory.

The [checker](proofs/ReplayGrimm.lean) traversed the dependencies of 12 target declarations, replayed 8,243 declarations in an empty Lean kernel and compared them to their originals. Its audit found only `propext`, `Classical.choice` and `Quot.sound` as axioms. It excludes `sorryAx`, native decision certificates and RH. The examples use Lean's kernel evaluation. To verify the hashes in [SHA256SUMS](SHA256SUMS), run `shasum -a 256 -c SHA256SUMS`.

## Source and credit

The underlying Hall reduction, private-factor deletion, pointwise weight bound and two explicit assignments come from the author's local `MorePrimeProjects.lean`. The present file isolates the Grimm material and adds the total shortfall bound, its application after deletion and the two boundary examples. It uses the [finite Hall theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Finite.lean) by Alena Gusakov, Bhavik Mehta and Kyle Miller.

OpenAI Codex assisted with mathematical development, Lean formalization, verification and writing. The replay harness adapts the RunTulsiReplay approach from the local project based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [upstream license](LICENSE.goldbach-local). Existing licenses and credits remain with their holders. No claim of historical priority or peer review is made.
