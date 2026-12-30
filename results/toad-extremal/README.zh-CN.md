# 从加法与乘法的差集精确读出短区间中的素数

刘玉林　｜　2026 年 12 月 30 日　｜　[English](README.md)

对正整数的非空有限集合 $A$，允许同一个数使用两次。定义

$$
D(A)=(A+A)\setminus(A\cdot A),\qquad
F_A(s)=\#\{(a,b)\in A^2:a+b=s,\ s\notin A\cdot A\}.
$$

$D(A)$ 记录哪些和没有对应的积，$F_A(s)$ 还记录每个这样的和出现了多少次，计入顺序。满足 $D(A)=\varnothing$ 的集合称为 Toad 集。

## 两个平方之间

设 $n\ge4$，$K_n=\lceil n^2/2\rceil+n$，$P_n$ 为 $n^2$ 与 $(n+1)^2$ 之间的素数集合。对所有 $A\subseteq\{1,\ldots,n^2\}$，只要 $|A|\ge K_n$，就有

$$
P_n\subseteq D(A).
$$

取 $A_*$ 为不超过 $n^2$ 的全部正奇数，再加上 $2,4,\ldots,2n$。这时 $|A_*|=K_n$ 且 $D(A_*)=P_n$。因此

$$
\min_{|A|\ge K_n}|D(A)|=\pi((n+1)^2)-\pi(n^2).
$$

同一个 $A_*$ 还让每个 $F_A(s)$ 同时取最小值。对 $s\in P_n$，最小值是 $2K_n+1-s$。对其他 $s$，最小值是零。最小缺陷集唯一，取得最小值的集合未必唯一。

例如 $n=6$，$K_n=24$。从 $1$ 到 $36$ 任取至少 $24$ 个不同整数，$37,41,43,47$ 一定是和，且不可能是积。各自至少出现 $12,8,6,2$ 次。取前 $23$ 个正整数就无法得到和 $47$。因此不能把统一阈值减一。

## 一般区间及等号

设 $2\le k\le M$，$P(M,k)=\{p\text{ 为素数}:M<p<2k\}$。不附加任何密度条件就有

$$
\bigcap_{\substack{A\subseteq\{1,\ldots,M\}\\|A|=k}}D(A)=P(M,k).
$$

证明只需把集合 $A$ 关于 $p/2$ 反射。$A$ 和 $p-A$ 都落在 $\{1,\ldots,p-1\}$ 中，相交部分的大小恰好是和为 $p$ 的有序对数。若 $M<p<2k$，二者必相交，且 $p$ 无法分解成集合内的积。反过来，取 $A=\{1,\ldots,k\}$ 可知任何不可避免的缺陷 $s$ 都在 $[2,2k]$ 中。若 $s\le M$，就能选取含 $1,s$ 的集合。若 $s$ 为合数，可将两个非平凡因子收入集合，因为每个因子都不超过 $s/2\le k$。所以 $s$ 必为大于 $M$ 的素数，而 $2k$ 是合数。

**何时同一个集合可以实现这个交集？** 令 $E=2(k-\lceil M/2\rceil)$，假设 $2\le E\le M$ 且存在 $2^j\le E$ 满足 $2^jE\ge2M$。较易检查的充分条件是 $2\le E\le M$ 且 $(E+1)^2\ge4M$。此时将不超过 $M$ 的全部正奇数与 $2,4,\ldots,E$ 合并，得到集合 $B$。它恰有 $k$ 个元素。对任何 $|A|\ge k$ 的集合都有

$$
D(B)=P(M,k)\subseteq D(A),\qquad
F_A(s)\ge F_B(s)=
\begin{cases}
2k+1-s,&s\in P(M,k),\\
0,&s\notin P(M,k).
\end{cases}
$$

把偶数和 $s\le 2M$ 写成 $2^i u$，其中 $u$ 为奇数。若 $i\le j$，直接取因子 $2^i$ 和 $u$，它们分别不超过 $E$ 和 $M$。若 $i>j$，取 $2^j$ 和 $s/2^j$，后者是至多为 $E$ 的偶数。奇数和若为合数，可取两个非平凡奇因子，均不超过 $M$。奇素数和若不超过 $M$，则有分解 $1\cdot s$，其余奇素数和必在窗口中。

对窗口内的素数 $p$，$B\cup(p-B)$ 正好覆盖从 $1$ 到 $p-1$ 的全部整数。反射计数因此取等。特别地，对任意有限组非负整数权重，加权总和也在 $B$ 上取最小值。

**偏离最小值需要付出多少？** 固定 $p\in P(M,k)$，令 $t$ 为从 $1$ 到 $p-M-1$ 缺失的整数个数。每缺少一个 $x$，反射覆盖就同时缺少 $x$ 和 $p-x$ 两点。于是

$$
F_A(p)-F_B(p)\ge 2(|A|-k)+2t.
$$

若窗口有素数，要对所有 $s$ 同时取得等号，充要条件为 $|A|=k$、$D(A)=P(M,k)$ 且对每个窗口内的素数 $p$，$A\cup(p-A)$ 覆盖 $\{1,\ldots,p-1\}$。这里的等号指 $F_A(s)=F_B(s)$。

## 两个猜想的逐点等价形式

* 对每个 $n\ge4$，勒让德命题在 $n$ 处成立，当且仅当 $\{1,\ldots,n^2\}$ 中的所有 Toad 集均满足 $|A|<K_n$。
* 对任意相邻素数 $M<q$，$M\ge5$，令 $r=\lfloor(\lfloor\sqrt{4M-1}\rfloor+1)/2\rfloor$。则 $\sqrt q-\sqrt M<1$ 当且仅当 $\{1,\ldots,M\}$ 中的所有 Toad 集均满足 $|A|<(M+1)/2+r$。这里 $(2r-1)^2<4M\le(2r+1)^2$，取 $E=2r$ 便可用一般区间公式。

[Hexagon 预印本 2612.05895 第 3 页](https://hexagonmath.org/pdf/2612.05895v1#page=3)在引理 2.4 中给出特定模板的零缺陷判据，并在命题 2.5 中从 Toad 集的有限性推出充分大时的两个素数命题。这里的极值问题允许任意集合，限制为元素个数，并区分不同素数及相应的有序对数。**上述结果并未证明勒让德猜想、Andrica 猜想或 Toad 有限性。** 若要证明前两者，仍须排除达到相应阈值的 Toad 集。

## Lean 文件

| 文件 | 主要定理 |
|---|---|
| [Extremal.lean](proofs/Extremal.lean) | minimum_defect、minimum_count、profile、minimizes、legendre_iff |
| [Unavoidable.lean](proofs/Unavoidable.lean) | unavoidable、sharp_at_six |
| [Interval.lean](proofs/Interval.lean) | least_window、model_minimizes、minimum_weight、prime_iff |
| [Stability.lean](proofs/Stability.lean) | slack、penalty、forced_prefix、optimal_iff |
| [Andrica.lean](proofs/Andrica.lean) | root_cutoff、andrica_iff、adjacent_iff |

模板分解引理取自作者的 [Toad 最大值项目](https://github.com/CherryRum/math-results/tree/studies-v1.2.0/results/toad-maxima/proofs)，只复用其中 8 个有限模块。Lean 4.36.0 已编译上表所列文件，不依赖黎曼猜想或解析数论的短区间估计。OpenAI Codex 协助推导、形式化与写作。本文不主张首证。

## 复验步骤

[编译日志](logs/rebuild.log)　｜　[空内核重放](logs/replay.log)　｜　[来源与许可](NOTICE.md)

31 个目标的依赖合并后共 13,569 条声明，全部在空内核重放并比对。仅用到 propext、Classical.choice、Quot.sound。装好 Git、elan 后在本目录运行

~~~sh
lake exe cache get
bash verify.sh
~~~

若另有使用相同 Mathlib 提交号的 Lake 项目，可改用以下命令复用依赖。

~~~sh
bash verify.sh /absolute/path/to/lake/project
~~~
