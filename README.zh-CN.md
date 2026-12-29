# 数学成果

**Yulin Liu · 独立研究者**　[English](README.md)

这里按研究问题收录可公开的结果。每个版本都附有源码、复验方法、参考文献和结论的适用范围。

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
