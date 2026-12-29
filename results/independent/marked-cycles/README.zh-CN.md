# 随机拆分中线性恢复的临界长度

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

从整数 $n\ge2$ 开始。若剩余长度是 $r$，就在 $1$ 到 $r$ 之间等概率抽取一个整数，按这个长度截下一段。重复这一步，直到余量为 0。用 $I$ 表示这次[随机拆分](proofs/RunChitaCut.lean#L13)是否只产生了一段，只有一段时 $I=1$，否则 $I=0$。

## 可以观察哪些量

给定正整数列表 $S$，按列表的顺序依次标记长度相符的段，同一段只能用一次。记符合要求的[标记方法数](proofs/RunChitaMark.lean#L12)为 $T_S$。例如，若拆分结果为 $(2,2,1)$，则

$$
T_{[2]}=2,\qquad T_{[2,2]}=2,\qquad T_{[1,1]}=0.
$$

取这些计数的有限实线性组合 $F$，用它估计 $I$。长度限制分别施加在每一项上，计算的是该项列表里所有标记长度之和。

## 最优误差何时降为零

若每一项的标记总长度至多为 $n-2$，则[最小平均绝对误差](proofs/RunChitaResult.lean#L36)为

$$
\min_F\mathbb E|I-F|=\frac1n.
$$

始终猜 $I=0$ 就能达到这个误差。证明按总段数的奇偶性构造[两种加权平均](proofs/RunChitaResult.lean#L26)，它们对所有允许的计数给出相同结果，对 $I$ 给出的结果却相差 $2/n$。

把长度限制放宽到 $n-1$，只用单个长度的计数就能对每一种拆分[精确恢复](proofs/RunChitaLast.lean#L47)。

$$
I=1-\frac1n\sum_{j=1}^{n-1}jT_{[j]}.
$$

若只有一段，它的长度为 $n$，求和结果为 0。若有多段，每段长度都不超过 $n-1$，求和便得到 $n$。上述误差下界限于这个随机模型和指定计数的线性组合。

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

[复验脚本](proofs/RunChitaReplay.lean)用 Lean 4.36.0 核对了 50 个目标，在空内核中重放并逐一比对了 9,748 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
