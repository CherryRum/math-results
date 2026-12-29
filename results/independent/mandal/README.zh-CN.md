# Mandal 修正欧拉函数方程的参数分类

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

对正整数 $n$，把它写成若干个素数幂的乘积，底数两两不同。对每个素数幂取欧拉函数值，加 1 后再相乘，得到

$$
\varphi^+(n)=\prod_{\ell^a\parallel n}\bigl(\varphi(\ell^a)+1\bigr).
$$

其中 $\ell^a\parallel n$ 表示 $\ell$ 是素数，且 $a$ 正好是 $\ell$ 在 $n$ 中的指数。若没有素数的平方整除 $n$，便有 $\varphi^+(n)=n$。

## 哪些参数给出无穷多组解

固定非负整数 $q$，考虑方程

$$
\varphi^+(n)+q=2p,\qquad n\ge1,\quad p\ \text{为素数}.
$$

[分类定理](proofs/MandalResults.lean#L201)给出无穷多组解的充要条件。

$$
q\not\equiv2\pmod4.
$$

在[余下的同余类](proofs/MandalResults.lean#L191)中，唯一的解是 $(q,p,n)=(2,2,2)$。这是因为 $4$ 从不整除 $\varphi^+(n)$。若 $q$ 除以 4 余 2，任何奇素数 $p$ 都会使 $2p-q$ 被 4 整除，只需再检查 $p=2$。

## 允许参数随范围增长

[统一计数下界](proofs/MandalResults.lean#L54)对充分大的整数 $X$ 成立。只要 $0\le q\le X/1000$ 且 $q$ 满足上述同余条件，就有至少

$$
0.048\,\frac{X}{\log X}
$$

个素数 $p$ 满足

$$
\frac{X}{1000}<p\le X,\qquad p\equiv1\pmod4,
$$

且 $p+1$ 和 $2p-q$ 都不含大于 1 的平方因子。令 $n=2p-q$ 便得到一组解，而且同时有 $\varphi^+(p)<\varphi^+(p+1)$。这里 $X$ 的起始阈值与 $q$ 无关，证明没有给出它的最小值。

[S. Mandal 原文第 906 页](https://nntdm.net/papers/nntdm-31/NNTDM-31-4-899-907.pdf#page=8)中的问题 6 和猜想 2.2 分别对应 [question6 和 conjecture22](proofs/MandalResults.lean#L101)。关于素数平移后的无平方因子条件，另见 [M. E. Changa 的工作](https://doi.org/10.1070/RM2003v058n03ABEH000637)。

证明使用 Mathlib 的算术级数素数定理及 [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean) 的 Brun–Titchmarsh 不等式。随包附带的 46 个上游模块保留原样，部分模块编译时会产生风格检查警告。本文的 4 个证明模块将警告视为错误。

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

[复验脚本](proofs/ReplayMandal.lean)用 Lean 4.36.0 核对了 7 个目标，在空内核中重放并逐一比对了 75,228 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
