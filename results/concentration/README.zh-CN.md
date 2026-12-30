# 素因子倒数幂和最常落在哪个区间？

刘玉林　｜　2026 年 12 月 30 日　｜　[English](README.md)　｜　[英文研究稿](paper/Concentration.pdf)　｜　[LaTeX](paper/Concentration.tex)　｜　[Lean 日志](logs/verification.log)

对每个正整数，把所有不同素因子的倒数取同一个幂再相加。

$$
S_k(n)=\sum_{p\mid n}p^{-k},\qquad k>0.
$$

例如 $12=2^2\times3$，所以 $S_1(12)=5/6$，$S_2(12)=13/36$。每个素因子只算一次。先从 $1$ 到 $X$ 等概率抽取一个整数，让 $X$ 趋向无穷。再给一个很小的区间长度 $\varepsilon$。把这个闭区间放在哪里，算出的倒数幂和才最有可能落在里面？

## 一　为什么 2 是特殊的？

一个大整数被 $2$ 整除的概率趋近一半。把奇素因子的贡献记作 $T$，结果就分成两份，各占一半。一份是 $T$，另一份是 $T+2^{-k}$。能否把这两份分开，取决于所有奇素数加起来有多重。

把临界指数记作 $\kappa_*$。研究稿证明下列方程有唯一实根，并给出范围

$$
\sum_{p>2}\left(\frac2p\right)^{\kappa_*}=1,
\qquad \frac74<\kappa_*<2 .
$$

| 指数 | 当区间充分短时，研究稿得到的结论 |
|---|---|
| $k>\kappa_*$ | 两份分布分开。最优区间恰好有两个，起点分别是 $0$ 和 $2^{-k}$ |
| $k=\kappa_*$ | 两份分布在一点接触。最优区间依然恰好是这两个 |
| $0<k<\kappa_*$ | 两份分布重叠。起点为零不再最优，所有最优区间都包含 $2^{-k}$ |

例如 $k=2$ 时，两个最优区间是 $[0,\varepsilon]$ 和 $[1/4,1/4+\varepsilon]$。取 $k=1$ 时，$[1/2,1/2+\varepsilon]$ 已严格优于 $[0,\varepsilon]$。在后一情形，稿件没有断言最优起点一定恰为 $1/2$。

[临界值的有限证书](proofs/Critical.lean)用整数四次方比较，证明仅取 $3$ 至 $97$ 的奇素数，在 $k=7/4$ 时总和便至少达到 $1.00718$。[间隙定理](proofs/Gap.lean)给出更强的逐点约束。对整数 $k\ge2$，任取一组奇素数，即使允许无穷多项，其贡献乘以 $2^k$ 后仍不超过

$$
\frac{17}{18}\left(\frac23\right)^{k-2}.
$$

只要选入素数 $2$，同样缩放后的和至少为 $1$。

## 二　相同的数有两种凑法，概率会变多少？

以概率 $1/p$ 独立选取每个素数 $p$，令 $B_p$ 表示是否选中。随机和 $Z_k=\sum_p B_p p^{-k}$ 描述上述极限分布。定义

$$
Q_k(\varepsilon)=\sup_x\Pr(x\le Z_k\le x+\varepsilon).
$$

[Erdős 与 Kátai 的工作](https://acta.bibl.u-szeged.hu/14725/1/math_041_fasc_003_004_295-305.pdf#page=3)已给出相关集中度的量级。本稿进一步给出以下系数公式，其中 $\gamma$ 是欧拉常数，$E$ 遍历有限奇素数集合。

$$
Q_k(\varepsilon)\sim\frac{k e^{-\gamma}}{\log(1/\varepsilon)}\,m(k),
\qquad
m(k)=1+\sum_{\sum_{p\in E}(2/p)^k=1}\prod_{p\in E}\frac1{p-1}.
$$

一个具体例子是唯一满足下式的 $1<k<2$。

$$
2^{-k}=3^{-k}+5^{-k}.
$$

这个指数下，选中 $2$ 和选中 $3,5$ 可以凑成同一个数。集合 $\{3,5\}$ 给系数增加 $1/((3-1)(5-1))=1/8$，故 $m(k)\ge9/8$。其他集合也可能贡献，不能把下界写成等号。这个特殊指数与第一节的临界指数不同。[Lean 存在性证明](proofs/Roots.lean)

每个正整数指数均有 $m(k)=1$，因为奇素数倒数的整数次幂相加，最简分母仍为奇数。实数指数的情况更微妙。稿件给出三个性质。

- $m(k)>1$ 的指数只有可数多个，却在 $(0,\kappa_*)$ 内稠密。任取其中一个小区间都能找到这样的指数。
- 预先定好任意正数 $\eta$，满足 $m(k)\ge 1+\eta$ 的指数只有有限多个。
- 在临界点以下任意有正长度的区间，$m$ 的总变差都是无穷大。但只要把每次变化的绝对值取 $r>1$ 次幂再累加，所有有限分割的结果都有统一上界。

[实指数的概率推导](notes/RealExponents.md)　｜　[等和集合的权重估计](notes/Heights.md)　｜　[有理数附近的估计](notes/Exchange.md)　｜　[端点展开](notes/Tail.md)

## 三　可以独立复用的 Lean 定理

给每个素数任意指定一个正权重 $a_p$，只要求素数越大，权重越小。用一批互不相同的有限素数集合凑出同一个值 $t$。给每种凑法记分，得分是集合内所有 $1/(p-1)$ 的乘积。只要 $t$ 既不等于零也不等于 $a_2$，则

$$
\boxed{\displaystyle
\sum_{E\in\mathcal F}\prod_{p\in E}\frac1{p-1}\le\frac{79}{80},
\qquad
\sum_{p\in E}a_p=t\quad(E\in\mathcal F).
}
$$

[完整的 Lean 定理](proofs/FullWeights.lean)对任意有限集合族 $\mathcal F$ 成立。单独取空集或 $\{2\}$ 都能得 $1$ 分。这个上界说明，即使把许多凑法合在一起，其他目标也追不上这两个值。证明中利用了一个小细节，奇数 $9$ 是合数，所以把求和从所有奇数改回素数时，可以明确扣掉一项。这里没有主张 $79/80$ 是最优常数。

## 四　历史结果和核验边界

[Toulmonde 2006 年的论文](https://www.impan.pl/shop/en/publication/transaction/download/product/83896#page=4)研究了欧拉函数的相关分布。其加性权重是 $-\log(1-1/p)$。小素数权重改变后，等式能否精确成立也会改变。普通倒数在零附近的展开已可从[既有端点研究](https://doi.org/10.1142/S1793042109001414)推出。本文重点讨论实指数变化、等和集合的贡献和最优区间的位置，未确认首证。

**Lean 已经核验了哪些部分？** 包括[奇素数集合的权重界](proofs/OddWeights.lean)、[等式根的存在性](proofs/Roots.lean)、[有限计数](proofs/Recovery.lean)、[多因子计数](proofs/AllDivisors.lean)、[交换恒等式](proofs/Exchange.lean)、[有条件的区间比较](proofs/Location.lean)和[接触点比较](proofs/Classification.lean)。大素数尾部覆盖把 [Nagura 的区间定理](https://doi.org/10.3792/pja/1195570997)列为显式前提。该前提没有被作为新公理写入。

**还需独立审阅的部分**包括从有限素数集合过渡到无限概率分布、统一误差估计、临界点的概率比较及整个系数函数的变差。研究稿中的三条主定理均未完成端到端形式化。OpenAI Codex 协助推导、写作和形式化。

## 五　复验方法

Lean 4.36.0 从源码编译了 13 个证明模块。83 个目标依赖的 20,520 条声明均在空内核重放并逐项比对，只使用 propext、Classical.choice、Quot.sound。未引入黎曼猜想、额外公理或原生判定。

在安装 Git 和 elan 后，从本目录运行

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
bash verify.sh
~~~

如有相同 Mathlib 版本的本地项目，可把后两行换成以下一行。

~~~sh
bash verify.sh /absolute/path/to/project
~~~

复验脚本沿用[上一版](https://github.com/CherryRum/math-results/tree/studies-v1.3.0/results/prime-reciprocals)的空内核重放方法，源于 RunTulsiReplay。见[上游许可](LICENSE.goldbach-local)。
