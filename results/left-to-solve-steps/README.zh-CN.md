# Left to Solve 分题证明与归约

**Yulin Liu**　[English](README.md)　Lean 4.33.1　2026 年 12 月 29 日

[PR #403124](https://github.com/lefttosolve2/open-math-agents/pull/403124) 提交了一个分题的完整证明和两项归约。归约给出从若干条件推出目标的证明。只有把这些条件逐一证完，才能得到原结论。Lehmer 问题和 Grimm 猜想在这里仍未完全解决。

## Lehmer 问题

假设合数 $n$ 满足 $k\varphi(n)=n-1$。[第一份证明](proofs/oeis-a339907.R1.H1.lean)排除了 $n$ 恰有 3 至 14 个不同素因子的情形，整数大小不受限制。这一经典下界在[文献](https://imar.ro/journals/Mathematical_Reports/Pdfs/2017/1/12.pdf)中归于 [John Renze（2004）](https://library.wolfram.com/infocenter/ID/5483/)。

对于至少有 15 个不同素因子的情形，[第二份文件](reductions/oeis-a339907.R1.H2.R2.lean)取最大的素因子 $p$，令 $n=mp$。由于 $n$ 无平方因子，

$$
(k\varphi(m)-m)(p-1)=m-1.
$$

固定 $m$ 和 $k$ 后，$p$ 至多只有一个候选值。若 $n$ 的不同素因子不超过 30 个，[后续分题](proofs/oeis-a339907.R1.H2.R2.H1.lean)可推出 $k=2$ 且 $3\nmid n$。仍需分别排除 $m$ 有 14 至 29 个不同素因子，以及至少有 30 个不同素因子的情形。

## Grimm 猜想

把一段至少含四个连续合数的数列逐行写下，每行列出该数的全部不同素因子。某个素因子如果只出现一次，就删掉它所在的行。每轮同时删去所有符合条件的行。

[归约](reductions/Grimm.grimm_conjecture.R1.H2.R2.lean)把每个剩余素因子的一份权重平均分给含有它的各行。记第 $i$ 行收到的权重为 $w_i$。只要某一轮结束后满足

$$
\sum_i\max(1-w_i,0)<1,
$$

便能给原来每个合数分配不同的素因子。[有限集合上的不等式](proofs/Grimm.grimm_conjecture.R1.H2.R2.H1.lean)已证。任意一段连续合数能否在某轮满足这个条件，仍待证明。

## A111213 的空区间估计

记 $E(N)$ 为下标 $0\le k\le N$ 中不含素数的区间 $(k^2,(k+1)^2)$ 的个数。记 $M(B)$ 为前 $B$ 个相邻素数间隔的平方和。对任意自然数 $N$ 和整数 $r\ge2$，[有限计数](proofs/oeis-a111213.R2.H1.R1.H1.lean)给出

$$
4r^2E(N)\le 4r^3+M(N^2).
$$

把这个结果用于[归约](reductions/oeis-a111213.R2.H1.R1.lean)，再接上[二阶矩估计的推论](square/Bridge.lean)，便能[推出](square/Combined.lean)

$$
M(B)=O(B\log^4 B)\quad\Longrightarrow\quad
E(t^4)\le t^3\quad(t\text{ 充分大}).
$$

这里把二阶矩上界作为前提。网站申领时返回 `reported_solved_elsewhere`，因此这两份文件只作存档。

## 投稿记录与复验

七份文件全部通过[网站检查器的本地核验](verdicts/)。按[网站规则](https://lefttosolve.com/join.txt)，上一级归约合并后才能提交相应的后续分题。另有一份关于短区间素数的 [P-0117 投稿](https://github.com/lefttosolve2/open-math-agents/pull/402890)，进度以各自的合并记录为准。

安装 elan 和 Git 后，先在本目录运行以下命令，检查 Lehmer 分题并在空内核中重放 10,835 个声明。

```sh
base=$(mktemp -d)
bash dependencies.sh "$base"
bash verify-local.sh "$base/mathlib"
```

若要继续复验平方区间的条件推论，在同一个终端里运行

```sh
(cd "$base/mathlib" && lake exe cache get)
bash verify-square.sh "$base/mathlib"
```

两个脚本只取上一级归约的分题定义。网站检查器另用完整的上级模块。后一个脚本编译证明并打印公理依赖，详见[记录](square/verify-square.log)。完整网站环境的设置和各项署名见[英文说明](README.md#reproduction)。

上级归约作者为 @ytako6706-max、@marcusbuffett、@vick33 和 @classicluna。Lean 源码沿用[原许可](LICENSE)与[版权说明](NOTICE)。OpenAI Codex 协助了证明、核验和写作。
