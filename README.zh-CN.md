# 数学研究与 Lean 证明

**Yulin Liu**　独立研究者　[English](README.md)　[全部版本](https://github.com/CherryRum/math-results/releases)

## 带限信号离最优解还有多远？

[中文说明](results/uniform-stability/README.zh-CN.md)　｜　[五页英文稿](results/uniform-stability/paper/Uniform.pdf)　｜　[离线计算器](https://github.com/CherryRum/math-results/releases/download/studies-v1.6.0/calculator.html)　｜　[Lean 复验包](https://github.com/CherryRum/math-results/releases/tag/studies-v1.6.0)

已知区间外正部积分的上界，就能估算频谱和整条信号的最大偏差。手里只有两列中点读数时，计算器会计入测量、分段和尾部误差。采样足够密时可以省去斜率上界。误差公式和一个采样格数的精确分界均已通过 Lean。

## 给定傅里叶系数后，区间外至少留下多少正部积分？

[中文说明](results/exterior-samples/README.zh-CN.md)　｜　[英文稿](results/exterior-samples/paper/Exterior.pdf)　｜　[Lean 复验包](https://github.com/CherryRum/math-results/releases/tag/studies-v1.5.0)

临界半径为 $1/2$ 时，原来的半频系数估计可以改写为精确的两段公式。对 $0<\eta\le 1/2$，最小值、取到等号的构造和曲线参数的唯一性均通过 Lean。新稿第 5 节进一步分析零点的位置和重数如何决定稳定性指数，这部分仍待独立审阅。

## 素因子倒数幂和最常落在哪个区间？

[中文说明](results/concentration/README.zh-CN.md)　｜　[英文研究稿](results/concentration/paper/Concentration.pdf)　｜　[下载 Lean 复验包](https://github.com/CherryRum/math-results/releases/tag/studies-v1.4.0)

给素数分配严格递减的正权重，把凑出同一个数的每种素数集合 $E$ 按 $\prod_{p\in E}1/(p-1)$ 计分。除零和素数 $2$ 的权重外，其他目标的总分不超过 $79/80$。[这个有限定理](results/concentration/proofs/FullWeights.lean)已经通过 Lean。英文稿进一步研究实数指数的变化、临界点以及最优区间的位置。涉及极限概率的结论仍待独立审阅。

## 素因子倒数和、两平方之间的极值与绝对差分

[下载研究稿和 Lean 复验包](https://github.com/CherryRum/math-results/releases/tag/studies-v1.3.0)　｜　[成果发布顺序](PUBLISHING.md)

**[素因子倒数和](results/prime-reciprocals/README.zh-CN.md)　｜　[实数附近的计数](results/prime-reciprocals/paper/LocalCounts.pdf)　｜　[阈值 2](results/prime-reciprocals/paper/Threshold.pdf)**　允许误差为 $1/\sqrt n$ 时，为什么靠近 $5/6$ 的整数比靠近 $1/6$ 的多？Lean 验证了小素因子集合的一致性、有理数判据和阈值处的有限上界。两篇英文稿给出渐近公式，解析部分仍待独立审阅。

**[和集与积集的差集极值](results/toad-extremal/README.zh-CN.md)**　设 $n\ge4$，从 $1$ 到 $n^2$ 至少选取 $\lceil n^2/2\rceil+n$ 个不同整数。能写成和却写不成积的数，最少恰有 $\pi((n+1)^2)-\pi(n^2)$ 个。同一个集合还能同时使各个和的有序表示数达到最小。这个最小值是否恒为正，仍然未知。

**[Layman 的素数差分问题](results/layman/README.zh-CN.md)**　Sophie Germain 素数列的相邻两阶正阶首项不能同时被 $3$ 整除。模 $12$ 判据和 OEIS A080209 的前 $513$ 个正阶均已通过 Lean 核验。一般情形仍然开放。

## 素数差分、集合最大值与 Giuga 同余

[下载本版源码和核验记录](https://github.com/CherryRum/math-results/releases/tag/studies-v1.2.0)　｜　[成果发布顺序](PUBLISHING.md)

**[等差数列中素数的前两阶绝对差](results/gilbreath-progressions/README.zh-CN.md)**　取 $k=7$ 就能推翻 OEIS A358691 注释中的附加猜想（1）。更一般地，对任意指定的正奇数 $r$，都能找到任意大的奇数 $k$，使 $G_1(k)=rk$，同时让 $G_2(k)/k$ 任意大。反例与一般定理均已通过 Lean 核验。

**[和集包含于积集时的最大值](results/toad-maxima/README.zh-CN.md)**　设 $A+A\subseteq A\cdot A$，从 $1$ 到 $\max A$ 最多缺少固定的 $t$ 个奇数。区间 $[X,2X]$ 内能作为最大值的不同整数有 $O(X^{0.895})$ 个，其中素数有 $O((t+1)X^{0.395})$ 个。Lean 证明给出了允许 $t$ 随 $X$ 增长的精确范围。

**[两类 Giuga 同余的计数](results/signed-giuga/README.zh-CN.md)　｜　[研究草稿](results/signed-giuga/paper/SignedGiuga.pdf)**　利用同一个平移量，把素因子计数转化为模双曲线上的点计数。有限步骤及其与 Erdős 第 313 题的联系已通过 Lean 核验。低于平方根量级的候选上界仍待独立复核。

## 素数与排列三则

[中英对照 PDF](results/independent/Three-notes.pdf)　[十一组证明目录](results/independent/README.zh-CN.md)　[下载本版源码和核验记录](https://github.com/CherryRum/math-results/releases/tag/studies-v1.1.0)

### 01　[连续三个素数给出的余数](results/independent/prime-remainders/README.zh-CN.md)

依次取连续三个素数，将前两个的乘积除以第三个。前五个余数为 $1,1,2,12,7$。奇数项与偶数项的个数之比从第 4 项的 $1$ 升至第 5 项的 $3/2$。继续往后，这个比值会趋于多少？

从 $p_0=2$ 开始给素数编号，记前 $N$ 个余数中奇数和偶数的个数为 $O_N$ 和 $E_N$。我们证明了

$$
O_N\le 4\sqrt{p_{N+1}},\qquad
\lim_{N\to\infty}\frac{O_N}{E_N}=0.
$$

这个估计允许出现无穷多个奇数项。

### 02　[七阶排列中的双下降](results/independent/double-descents/README.zh-CN.md)

若 $w_{i-1}>w_i>w_{i+1}$，就说排列在位置 $i$ 有双下降。对 $1$ 至 $7$ 的所有排列，按唯一双下降出现的位置计数，依次得到

$$
\begin{array}{c|rrrrr}
i&2&3&4&5&6\\\hline
d(7,i)&426&363&462&363&426
\end{array}
$$

因而 $426/363<462/363$，与 Zhu 猜想 6.3 的偶数分支方向相反。Yufeng Liu 的预印本也列出了同一例外。这里用 Lean 核验了全部 $5\,040$ 个排列。

### 03　[素数及其后继数的欧拉函数值](results/independent/totient-neighbors/README.zh-CN.md)

对素数 $p$，普通欧拉函数从 $p$ 到 $p+1$ 只在 $p=2$ 时增大，在 $p=3$ 时相等，在 $p>3$ 时减小。这个区别关系到如何读 Mandal 论文中的一个式子。以 $p=5$ 为例，普通函数和修正函数的变化方向恰好相反。

$$
\begin{aligned}
\varphi(5)&=4>2=\varphi(6),\\
\varphi^+(5)&=5<6=\varphi^+(6).
\end{aligned}
$$

## 其他独立证明

以下八组与上面三则均可单独复验，全部使用 Lean 4.36.0，不依赖黎曼猜想。

**傅里叶分析与积分**　[带限函数的正部积分](results/independent/fourier/README.zh-CN.md)给出下确界 $\max(1-2d,0)$，并刻画临界半径 $d=1/2$ 附近的极值行为。[消失矩问题](results/independent/one-moment/README.zh-CN.md)求出余弦、双曲余弦和指数三个核的积分极值。

**欧拉函数与丢番图方程**　[修正欧拉函数](results/independent/mandal/README.zh-CN.md)和[佩尔方程](results/independent/pell/README.zh-CN.md)分别给出无穷多解及唯一解的参数条件。[既约分母](results/independent/denominators/README.zh-CN.md)研究两个欧拉函数商的增长。[Lehmer 问题](results/independent/lehmer/README.zh-CN.md)给出合数反例的大小、素因子个数与同余限制。

**组合与概率**　[随机拆分](results/independent/marked-cycles/README.zh-CN.md)确定线性恢复误差何时降为零。[Grimm 匹配判据](results/independent/grimm/README.zh-CN.md)给出连续合数能分配到互异素因子的充分条件。

## 素数间隔与平方区间

[平方区间扩展](results/square-row-applications/README.zh-CN.md)复用 A111252 的证明。固定一个既约剩余类。对其中几乎所有满足 $2N<p\le4N$ 的素数 $p$，从 $\lfloor p/2\rfloor$ 和 $p$ 开始的两组平方区间，直到平移 $\lfloor N^{1/5}\rfloor$ 为止，每个区间都含有素数。

[素数间隔应用](results/prime-gap-applications/README.zh-CN.md)讨论 Erdős 233 的四次对数上界、Baker–Harman–Pintz 的 0.525 指数和 Erdős 462。独立推论明列所需的分析估计。完整应用使用第三方黎曼猜想形式化，沿用编译缓存核查了公理依赖，尚未从零重放。

[网站分题与归约](results/left-to-solve-steps/README.zh-CN.md)收录七份通过本地检查的 Lean 4.33.1 文件，其中三份见 [PR #403124](https://github.com/lefttosolve2/open-math-agents/pull/403124)。

## P-0117 · 几乎所有短区间都含有素数

[中文说明](results/prime-gap-density/README.zh-CN.md) · [复验包 ZIP](https://github.com/CherryRum/math-results/releases/download/p0117-v1.0.0/P0117-Lean.zip) · [独立 Lean 证明](results/prime-gap-density/lean-4.33.1/MomentToIntervals.lean) · [完整版及上游依赖](results/prime-gap-density/full-4.36.0) · [网站版](results/prime-gap-density/oma)

把不含素数的起点按相邻素数间隔计数，就能从间隔二阶矩估计推出原题。独立版明示这个条件，完整版使用第三方 RH 证明。这里记录形式化和核验过程，不主张首证。

## 相邻平方数之间的素数与素数宽度

取素数 $p$，令 $k=⌊√p⌋$。夹住它的两个相邻平方数的差是 $2k+1$。我们在 Lean 中证明，满足这个差也为素数的 $p$ 有无穷多个。例如 29 和 31 都在 25 与 36 之间，宽度都是 11。项目还分别证明了不同素数宽度的无穷性，以及一组平移区间同时含素数的渐近计数。

| 文件 | 内容 |
|---|---|
| [4.33.1 完整单文件 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.33.1.zip) | 推荐复验 A111252。仅导入 Mathlib，已包含空区间上界的证明 |
| [4.36.0 完整单文件 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-Standalone-4.36.0.zip) | 同一条无条件证明，适用于原开发环境 |
| [网站格式 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.1.0/A111252-OMA-4.33.1.zip) | 需要导入题面模块。[本地核验记录](results/prime-width-dyadic/oma) |
| [三段计数的中文解释](results/prime-width-dyadic/README.zh-CN.md) | 为什么只要控制 $[N,2N)$ 内的空区间，就能证明无穷性 |
| [英文短文](results/prime-square-intervals/paper/Hilliard-EN.pdf) | 两种数学论证及适用范围 |
| [完整证明 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/Hilliard-Lean-4.36.0.zip) | Lean 4.36.0，包含完整分析依赖的源码。Mathlib 需按说明安装 |
| [旧版条件推论 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/A111252-Reduction-4.33.1.zip) | Lean 4.33.1，仅导入 Mathlib。证明从空区间估计到原题的推论，估计本身由完整版提供 |
| [复验步骤与文献](results/prime-square-intervals) | 定理名称、公理检查、已有工作及依赖说明 |

此结果允许存在空区间，勒让德猜想仍需另证。无穷性已有文献途径，这里不主张首证。项目使用 OpenAI Codex 协助探索、形式化、核验和写作。引用时请标明作者、成果标题、版本和[发布链接](https://github.com/CherryRum/math-results/releases)。
