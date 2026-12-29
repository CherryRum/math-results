# 数学成果

**Yulin Liu · 独立研究者**　[English](README.md)

这里按研究问题收录可公开的结果。每个版本都附有源码、复验方法、参考文献和结论的适用范围。

## 相邻平方数之间的素数与素数宽度

取素数 $p$，令 $k=⌊√p⌋$。夹住它的两个相邻平方数的差是 $2k+1$。我们在 Lean 中证明，满足这个差也为素数的 $p$ 有无穷多个。例如 29 和 31 都在 25 与 36 之间，宽度都是 11。项目还分别证明了不同素数宽度的无穷性，以及一组平移区间同时含素数的渐近计数。

| 文件 | 内容 |
|---|---|
| [英文短文](results/prime-square-intervals/paper/Hilliard-EN.pdf) | 两种数学论证及适用范围 |
| [完整证明 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/Hilliard-Lean-4.36.0.zip) | Lean 4.36.0，包含完整分析依赖的源码。Mathlib 需按说明安装 |
| [单文件 ZIP](https://github.com/CherryRum/math-results/releases/download/squares-v1.0.0/A111252-Reduction-4.33.1.zip) | Lean 4.33.1，仅导入 Mathlib。证明从空区间估计到原题的推论，估计本身由完整版提供 |
| [复验步骤与文献](results/prime-square-intervals) | 定理名称、公理检查、已有工作及依赖说明 |

此结果允许存在空区间，勒让德猜想仍需另证。无穷性已有文献途径，这里不主张首证。项目使用 OpenAI Codex 协助探索、形式化、核验和写作。引用时请标明作者、成果标题、版本和[发布链接](https://github.com/CherryRum/math-results/releases/tag/squares-v1.0.0)。
