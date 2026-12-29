# 相邻素数间隔与最小素因子

**Yulin Liu** · [English](README.md)

三个题目可分别阅读。[独立版](GapConsequences.lean)只导入 Mathlib，把所需估计写成显式条件。[RH 条件版](UnderRH.lean)以黎曼猜想为参数，接入解析数论证明。[应用版](Linked.lean)使用第三方 RH 形式化补上这个参数。此处不主张独立证明了黎曼猜想，也不主张三个题目的首证。

### 1. [Erdős 233 的四次对数上界](https://lefttosolve.com/p/Erdos233.erdos_233.variants.upper_bound_unconditional)

从 $p_0=2$ 开始给素数编号，令 $g_n=p_{n+1}-p_n$，$M(N)=\sum_{n<N}g_n^2$。对任意固定的 $B>7/12$，充分大的 $N$ 满足 $M(N)<BN(\log N)^4$。取 $B=1$，立即得到四次对数上界。主问题要求的 $O(N(\log N)^2)$ 仍差两个对数因子。[P-0117](https://github.com/CherryRum/math-results/tree/p0117-v1.0.0/results/prime-gap-density) 中控制空区间比例也使用了同一个二阶矩估计。

### 2. [Baker–Harman–Pintz 的 0.525 指数](https://lefttosolve.com/p/CramerConjecture.cramer_conjecture.variants.baker_harman_pintz)

独立版给出更一般的推论。若有上述四次对数上界，则每个固定的 $a>1/2$ 都满足

$$
g_n\le p_n^a\qquad(n\text{ 充分大}).
$$

因为 $n<p_n$，第 $n$ 个间隔的平方也算在 $M(p_n)$ 中。取 $\delta=2a-1$，只要 $M(N)=o(N^{1+\delta})$ 就够了。令 $a=0.525$ 就能得到题面。这里的推导需要强二阶矩输入，没有复现原作者的证明方法，也没有解决 Cramér 猜想。

### 3. [Erdős 462](https://lefttosolve.com/p/Erdos462.erdos_462)

对 $[x,x+C\sqrt{x}(\log x)^2]$ 中的合数 $m$，把每个数的最小素因子除以它自身，再相加得到 $S_C(x)$。估计给出，对于任意 $\varepsilon>0$，先取充分大的 $C$，再取充分大的实数 $x$，就有

$$
|S_C(x)-4C|\le\varepsilon\sqrt C.
$$

取 $\varepsilon=1$、$C\ge1$，可得 $S_C(x)\ge3C$。加回素数的贡献并把起点限制为整数，便证明了题目所需的正下界。该论证允许 $x$ 的起始阈值随 $C$ 变化，不能据此推出每个小 $C$ 都适用。

### 如何复验

在本目录运行 `lake exe cache get` 和 `sh check.sh`。[独立版记录](standalone.log)包含 6 个目标、18,213 个声明的空内核重放及逐项比对。[完整审计](full-audit.log)重新编译了三个应用文件，覆盖 13 个目标和 222,819 个声明，分别核对每个目标是否使用上游 RH 证明，只允许三项标准公理。完整审计沿用外部模块的缓存，没有对全部依赖做一次从头编译和重放。复验脚本提供该选项。

[源码核对](sources.log)覆盖 Mathlib 及其依赖之外的 1,570 个文件。完整复验需要先取得 [P-0117 复验包](https://github.com/CherryRum/math-results/releases/download/p0117-v1.0.0/P0117-Lean.zip)。见[英文说明](README.md)中的完整步骤、上游来源及授权。OpenAI Codex 协助了数学探索、形式化、复验与写作。
