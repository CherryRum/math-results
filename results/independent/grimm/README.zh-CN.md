# 用权重判定连续合数能否分配到不同素因子

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

[Grimm 猜想](https://lefttosolve.com/p/Grimm.grimm_conjecture)问，能否给任意一段连续合数中的每个数各选一个素因子，使选出的素因子两两不同？这里证明了一个充分条件。每段连续合数能否在某轮删除后满足这个条件，[仍需另证](proofs/Grimm.lean#L240)。

## 如何计算总缺口

把第 $i$ 个数的不同素因子列成一行，记为 $A_i$。若某行有一个素因子只出现在该行，就把这一行标出。每轮同时删除所有标出的行，再在剩余行中重新判断。可以做任意有限轮，也可以一轮都不做。

设剩余行的下标集合为 $T$。每个剩余素因子拿出 1 份权重，平均分给含它的各行。记出现次数和每行分到的权重分别为

$$
d_T(p)=\#\{j\in T:p\in A_j\},
\qquad
w_T(i)=\sum_{p\in A_i}\frac{1}{d_T(p)}.
$$

[匹配判据](proofs/Grimm.lean#L221)只累计各行不足 1 份的部分。只要有一轮结束时满足

$$
D(T)=\sum_{i\in T}\max(1-w_T(i),0)<1,
$$

就能为原来所有的数选出互不相同的素因子。

## 为什么小于 1 就够了

任取一组剩余行 $S\subseteq T$。每个素因子最多给这组行贡献 1 份权重，所以

$$
|S|\le \left|\bigcup_{i\in S} A_i\right|+D(T)
<\left|\bigcup_{i\in S} A_i\right|+1.
$$

两边的集合大小都是整数，所以这组行至少有同样多个不同的素因子。这就是 [Hall 条件](proofs/Grimm.lean#L174)。如果原来的行中有一组违反 Hall 条件，取其中行数最少的一组。它不可能有某行独占一个素因子，否则删掉那一行还能得到更小的反例。因此[这组行](proofs/Grimm.lean#L50)会一直留下来，构成矛盾。

## 判据的适用范围

在[一般集合的例子](proofs/Grimm.lean#L250)中，三行 $\{2\}$、$\{2,3,5\}$、$\{3,5\}$ 的第一行只分到半份，但总缺口也只有半份，足以保证匹配。若两行都是 $\{2\}$，总缺口恰为 1，匹配失败。这些例子允许任意有限集合。连续合数的情形能否放宽这个界限，仍是另一个问题。

文件还核对了两段具体的素因子分配，分别为 [524 至 540](proofs/Grimm.lean#L271) 和 [11744 至 11776](proofs/Grimm.lean#L311)。这两例没有覆盖其他区间。

## 复验

在 Linux 或 macOS 上安装 Git、elan 和 Python 3.9 或更高版本，在本目录运行

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

若已有项目使用 [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，可用下面的命令代替最后两行，复用已有缓存。

```sh
python3 verify.py /absolute/path/to/lake/project
```

[复验脚本](proofs/ReplayGrimm.lean)用 Lean 4.36.0 核对了 12 个目标，在空内核中重放并逐一比对了 8,243 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助数学推导、Lean 形式化、复验和撰写说明。
