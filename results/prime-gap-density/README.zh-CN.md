# 用相邻素数间隔的二阶矩研究几乎所有短区间

**Yulin Liu** · [English](README.md) · [P-0117 原题](https://lefttosolve.com/p/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117)

给定任意固定的正数 $\varepsilon$，在整数 $1\le x\le X$ 里，数一数有多少个起点使 $(x,x+x^\varepsilon]$ 里一个素数也没有。记这个数为 $E_\varepsilon(X)$。原题要求证明，当实数 $X$ 趋向无穷时，$E_\varepsilon(X)/X$ 趋于零。即使 $x$ 本身是素数，左端点也不计入区间。

**本仓库分开保存两种证明。** [独立版](lean-4.33.1/MomentToIntervals.lean)只导入 Mathlib，证明了有限计数不等式，以及从二阶矩上界到原题的推论。[完整版](full-4.36.0/P0117.lean)借助第三方 RH 形式化推到原题，依赖来源见[复验说明](full-4.36.0/deps/)。此处不主张独立证明了 RH，也不主张首次解决 P-0117。

## 为什么只要控制间隔的平方和

令 $p_0=2$，按顺序记素数为 $p_i$，相邻间隔为 $g_i=p_{i+1}-p_i$，记 $M(N)=\sum_{i<N} g_i^2$。例如素数 23 和 29 之间的间隔长 6。若从 24 开始的区间一直到 29 还没有结束，它就含有素数 29。只有区间在 29 之前结束，24 才可能算作例外。

先单独算 $\sqrt X$ 以内的起点，它们至多有 $\sqrt X$ 个。更大的例外起点所在的间隔至少长 $X^{\varepsilon/2}$。一个长度为 $g_i$ 的间隔最多容纳 $g_i$ 个起点，而对这些长间隔有 $g_i\le g_i^2/X^{\varepsilon/2}$。加起来就得到

$$
E_\varepsilon(X)\le \sqrt X+\frac{M(\lfloor X\rfloor)}{X^{\varepsilon/2}}.
$$

这里取前 $\lfloor X\rfloor$ 个间隔，包含右端点越过 $X$ 的那一个。如果 $M(N)=O(N\log^4 N)$，则充分大的 $X$ 满足

$$
0\le\frac{E_\varepsilon(X)}{X}\le X^{-1/2}+C\frac{\log^4 X}{X^{\varepsilon/2}}\longrightarrow0.
$$

[网站版 R2](oma/)还把条件放宽到对每个 $\delta>0$ 都有 $M(N)=o(N^{1+\delta})$。取 $\delta=\varepsilon/2$ 就够了。网站文件中，H1 的有限计数已有证明，H2 的二阶矩估计仍需分析输入。[衔接证明](oma/FromFourthLog.lean)给出了四次对数估计如何推出 H2。这个极限允许例外存在，无法由此断定每两个相邻平方数之间都有素数。

## 复验范围

- 在 `lean-4.33.1` 或 `lean-4.36.0` 内运行 `lake exe cache get`，再运行 `sh check.sh`。两个版本的数学源码相同。独立版分别在空内核中重放并核对了 [18,766](lean-4.33.1/replay.log) 和 [19,119](lean-4.36.0/replay.log) 个声明。
- 完整版中的 `ShortIntervals.underRH` 明示假设 RH。最终 `main` 通过 [applied_cramer](full-4.36.0/deps/src/RunNoriApplied.lean) 调用上游的 `riemannHypothesis`。两条定理合计涉及的 221,457 个声明已全部通过空内核重放和比对，[公理审计](full-4.36.0/verification.log)只发现三项标准公理。初次复验时核对了 Mathlib 及其依赖之外的 1,003 个源文件，重新编译了 36 个本地模块和终点定理，部分第三方编译产物沿用缓存。

## 网站收录记录

[第 402890 号 PR](https://github.com/lefttosolve2/open-math-agents/pull/402890) 于北京时间 2026 年 12 月 30 日 01:02:41 合并。[官方检查](oma/R2.official-verdict.json)只覆盖 R2 归约。网站另有[在 RH 假设下推出原题的证明](https://lefttosolve.com/r/156598)。

**H1　有限计数。** 我的证明已收进 [12 月 29 日 17:53 发布的压缩包](https://github.com/CherryRum/math-results/releases/tag/p0117-v1.0.0)。网站于次日 01:07:36 收到 [@zebramaster 的另一份证明](https://lefttosolve.com/r/175112)，并已[合入主分支](https://github.com/lefttosolve2/open-math-agents/commit/f702f5f88dc0366ff9da6779aaf693ec9131ff90)。仓库保留我的源码和本地检查记录，未向网站重复提交。

**H2　二阶矩估计。** [H2.lean](full-4.36.0/H2.lean) 按照 R2 的原命题写了两条定理。`h2UnderRH` 以 RH 为假设，`h2WithExternalRH` 调用第三方 RH 证明。[本地核验记录](full-4.36.0/H2.verify.log)分别检查了两条依赖链，空内核重放的 221,437 个声明逐项比对一致。它们与原题复验的声明大多重合。这个文件依赖[网站 Lean 4.33.1 环境以外的模块](https://github.com/lefttosolve2/open-math-agents/issues/191295#issuecomment-7970844684)，目前仅供本地复验。[复验说明](full-4.36.0/deps/) · [来源与 AI 辅助说明](NOTICE.md)
