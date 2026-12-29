# 数学成果

**Yulin Liu · 独立研究者**　[English](README.md)

这里按研究问题收录可公开的结果。每个版本都附有源码、复验方法、参考文献和结论的适用范围。

## [本次发布的 11 个 ZIP](https://github.com/CherryRum/math-results/releases/tag/studies-v1.0.0)

### 八组可以独立复验的结果

[每组都有单独下载链接](results/independent)。八组均用 Lean 4.36.0 编译，在空内核中重放各自目标的依赖并逐项比对，都不依赖黎曼猜想。建议先读前三组，每一组都回答了一个完整的分类或最值问题。

| 成果 | 证明了什么 |
|---|---|
| [傅里叶变换与带限函数](results/independent/fourier) | 指定函数类中，归一化区间外正质量的下确界为 $\max(1-2d,0)$。仅在 $d=1/2$ 时无法取得，逼近临界值的代价首项常数为 $1/(4\pi)$。 |
| [Mandal 修正欧拉函数](results/independent/mandal) | 对每个非负整数 $q$，方程 $\varphi^+(n)+q=2p$ 有无穷多组解的充要条件是 $q\not\equiv2\pmod4$，其中 $p$ 为素数。还给出了允许 $q$ 随范围增长的计数下界。 |
| [Pell 方程的乘数分类](results/independent/pell) | 当 $x^2-2y^2=1$ 且 $\varphi(x)\mid my$ 时，非平凡自然数解只有 $(3,2)$ 的充要条件是 $4\nmid m$ 且 $6\nmid m$。 |
| [欧拉函数商的分母](results/independent/denominators) | $(n^2-1)/\varphi(n)^2$ 和 $(n^2+1)/\varphi(n)^2$ 约分后的分母都趋于无穷。 |
| [一个消失矩下的最优积分](results/independent/one-moment) | 求出余弦、双曲余弦和指数三种核的积分最大值及其对偶最小值，构造了取到等号的函数。 |
| [随机拆分与线性恢复](results/independent/marked-cycles) | 在递归拆分模型里，标记长度预算从 $n-2$ 增至 $n-1$，最优平均绝对误差从 $1/n$ 降为零。 |
| [Lehmer 必要条件](results/independent/lehmer) | 合数反例必须大于 $10^{26}$，至少有 15 个不同的素因子，且除以 131072 余 1。仍有更大范围待排除。 |
| [Grimm 匹配判据](results/independent/grimm) | 删去有独占素因子的行后，若剩余各行的权重总缺口小于 1，即可为原来各数分配不同的素因子。尚未证明所有合数段都满足这个条件。 |

### 平方区间扩展、素数间隔与网站提交

[平方区间扩展](results/square-row-applications/README.zh-CN.md)复用 A111252 的证明，不依赖黎曼猜想。把 $(k^2,(k+1)^2)$ 叫作第 $k$ 行。固定一个既约剩余类，取其中 $2N<p\le4N$ 的素数。对几乎所有这样的 $p$，从 $\lfloor p/2\rfloor$ 和 $p$ 开始的两组行，直到平移 $\lfloor N^{1/5}\rfloor$ 为止，每一行都含有素数。还能证明任给固定 $K$，有无穷多对相邻素数的平方之间至少有 $K$ 个素数。此处不能把“无穷多对”换成“每一对”。

[素数间隔应用](results/prime-gap-applications/README.zh-CN.md)涵盖 Erdős 233 的四次对数上界、Baker–Harman–Pintz 的 0.525 指数和 Erdős 462。独立推论把分析估计列为前提，完整应用接入第三方 RH 形式化。完整依赖沿用编译缓存做了公理审计，尚未从零重放。

[网站提交清单](results/left-to-solve-steps)列出七份通过网站检查器本地核验的 Lean 4.33.1 文件。其中 A339907 的一份分题证明以及 Lehmer、Grimm 的两份归约已通过 [PR #403124](https://github.com/lefttosolve2/open-math-agents/pull/403124) 提交。归约把目标化为若干条件，仍须逐一证明。网站收录状态以实际合并记录为准。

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
