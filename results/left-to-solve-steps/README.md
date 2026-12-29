# Lean proofs and reductions for Left to Solve · 网站分题与归约

**Yulin Liu** (@CherryRum) · Lean 4.33.1 · 2026-12-29

[PR #403124](https://github.com/lefttosolve2/open-math-agents/pull/403124) contains one proof of a subproblem and two reductions. All seven files below passed the site's checker **locally** with their parent modules. See the [local verdicts](verdicts/). A reduction proves an implication from explicit hypotheses. Neither the full Lehmer problem nor the full Grimm conjecture is settled here.

| Problem | File and scope | Submission at release |
|---|---|---|
| [A339907 R1.H1](https://lefttosolve.com/p/oeis-a339907.R1.H1) | [Proof](proofs/oeis-a339907.R1.H1.lean) excluding 3 through 14 distinct prime factors, with no size cutoff | Submitted · 已提交分题证明 |
| [A339907 R1.H2](https://lefttosolve.com/p/oeis-a339907.R1.H2) | [Reduction](reductions/oeis-a339907.R1.H2.R2.lean) by removing the largest prime | Submitted · 已提交归约 |
| [Grimm R1.H2](https://lefttosolve.com/p/Grimm.grimm_conjecture.R1.H2) | [Reduction](reductions/Grimm.grimm_conjecture.R1.H2.R2.lean) to a fractional Hall bound and an arithmetic condition | Submitted · 已提交归约 |
| A339907 R1.H2.R2.H1 | [Proof](proofs/oeis-a339907.R1.H2.R2.H1.lean) of the multiplier restriction up to 30 factors | Awaiting parent merge · 等待上级归约合并 |
| Grimm R1.H2.R2.H1 | [Proof](proofs/Grimm.grimm_conjecture.R1.H2.R2.H1.lean) of the finite Hall inequality | Awaiting parent merge · 等待上级归约合并 |
| [A111213 R2.H1](https://lefttosolve.com/p/oeis-a111213.R2.H1) | [Reduction](reductions/oeis-a111213.R2.H1.R1.lean) to finite counting and a gap moment | Archive only · 网站暂不接收 |
| A111213 R2.H1.R1.H1 | [Proof](proofs/oeis-a111213.R2.H1.R1.H1.lean) of the finite counting inequality | Archive only · 网站暂不接收 |

The [submission rules](https://lefttosolve.com/join.txt) require parent reductions to be on upstream main before their child proofs can be filed. The A111213 desk returned `reported_solved_elsewhere` at the claim stage. The earlier [P-0117 submission](https://github.com/lefttosolve2/open-math-agents/pull/402890) is separate. Follow the PRs for live status.

## Mathematical content · 结论与边界

**Lehmer.** If a composite $n$ satisfies $k\varphi(n)=n-1$, the first proof eliminates the bounded range of distinct prime factors in R1.H1. The fifteen-factor lower bound is attributed to [John Renze (2004)](https://library.wolfram.com/infocenter/ID/5483/) in the [literature](https://imar.ro/journals/Mathematical_Reports/Pdfs/2017/1/12.pdf). In the remaining branch, write $n=mp$ with $p$ the largest prime factor. Then

$$
(k\varphi(m)-m)(p-1)=m-1.
$$

For fixed $m,k$ there is at most one candidate for $p$. When $n$ has at most 30 distinct prime factors, the follow-up proof gives $k=2$ and $3\nmid n$. The prime exclusions for 14 through 29 factors of $m$ and for at least 30 factors of $m$ are open in this reduction.

第一份证明对整数大小没有上限，只限制素因子的种数。第二份把更大范围的任务化为判断一个候选数能否为素数。还没有排除所有候选数。

**Grimm.** For a run of at least four composites, iteratively delete rows with a prime divisor unique to that row. Each surviving prime distributes one unit evenly over the rows it divides. Write $w_i$ for the weight received by row $i$. If at some round $\sum_i\max(1-w_i,0)<1$, the whole run admits distinct prime representatives. The proof for finite families is complete. Whether every run admits such a round remains open here.

每行不必都分到一整份。只要所有不足一份的行加起来缺口小于一，就能为原来的每个合数分到不同的素因子。普遍满足这一条件仍需证明。

**A111213.** Let $E(N)$ count empty open square intervals with indices $0\le k\le N$ and let $M(B)$ be the sum of squares of the first $B$ consecutive prime gaps. For every natural $N$ and integer $r\ge2$, the finite step gives

$$
4r^2 E(N)\le 4r^3 + M(N^2).
$$

The [bridge](square/Bridge.lean) and [composition](square/Combined.lean) prove that $M(B)=O(B\log^4 B)$ implies $E(t^4)\le t^3$ for all sufficiently large natural $t$. The moment estimate is an explicit hypothesis here.

多段连续的空平方区间可能落在同一个素数间隔内，有限计数证明会处理重叠计数问题。四次对数上界在这个文件中仍是前提。这里的两份材料只做公开存档。

## Reproduction · 复验

For the first proof, use elan, Git and a Unix shell. The following commands set up Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and run the [independent replay](verification.log) for 10,835 reachable declarations.

```sh
base=$(mktemp -d)
bash dependencies.sh "$base"
bash verify-local.sh "$base/mathlib"
```

To check the square implication with a full Mathlib cache, also run

```sh
(cd "$base/mathlib" && lake exe cache get)
bash verify-square.sh "$base/mathlib"
```

Both scripts use exact H1 definitions extracted from the upstream reductions, excluding the catalogue answer declarations. The first script replays the proof in an empty kernel. The second compiles the reduction, finite proof, bridge and composition and prints their final axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are used by the conclusions.

For a full site check, use a separate [open-math-agents checkout](https://github.com/lefttosolve2/open-math-agents/tree/c817e9d926c97efd5350e52cc76fe3e5ba24df1c) and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache. Set `OMA_FC` to the latter's absolute path. Copy the seven files from `reductions/` and `proofs/` into their corresponding directories in the site checkout. Use the site's own parent modules for this check. In its root, run `OMA_LINT_MERGED=1 bash tools/check.sh proofs/oeis-a339907.R1.H1.lean` and repeat with each file's relative path. The files under `verdicts/` record this check. They make no claim about the remote review.

独立复验脚本只导入相应分题的定义。网站检查另用完整的上级模块。七份文件通过了本地检查，其中三份已送交网站，提交结果以网站合并记录为准。

## Credits

The parent reductions are by @ytako6706-max (A339907), @marcusbuffett (Grimm) and @vick33 after @classicluna (A111213). Statement credits include @JeremyDevs and @unserus. The Lean sources follow the site's [Apache 2.0 license](LICENSE) and [notice](NOTICE). The [OEIS Foundation](https://oeis.org/) provides [A339907](https://oeis.org/A339907) and [A111213](https://oeis.org/A111213) under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). OpenAI Codex assisted with the mathematics, formalization, testing and writing. This archive makes no claim of historical priority.
