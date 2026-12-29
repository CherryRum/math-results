# Lehmer 欧拉函数问题中合数反例的必要条件

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

若整数 $n>1$ 满足 $\varphi(n)\mid n-1$，它一定是素数吗？记 $\omega(n)$ 为 $n$ 的不同素因子个数，记 $k=(n-1)/\varphi(n)$。本组证明排除了两类合数，完整的 Lehmer 问题仍未解决。

## 大小、素因子个数与余数

任何合数反例都必须同时满足

$$
n>10^{26},\qquad \omega(n)\ge15,\qquad
n\equiv1\pmod{131072}.
$$

[素因子个数的下界](proofs/LehmerCases.lean#L645)对任意大的 $n$ 都成立。[大小下界](proofs/LehmerCases.lean#L738)也排除了端点 $10^{26}$。有限搜索按素因子的组合分类，由 Lean 内核核对，无须从 1 开始逐个检查到 $10^{26}$。

若 $3\mid n$ 或 $k\ge3$，则[至少有 31 个不同素因子](proofs/LehmerCases.lean#L630)。所以当反例恰有 15 至 30 个不同素因子时，必有 $3\nmid n$ 且 $k=2$。

## 模数 131072 从哪里来

[同余条件](proofs/Residue.lean#L56)利用了 $131072=2^{17}$。合数反例必为奇数且不含大于 1 的平方因子，因此

$$
\varphi(n)=\prod_{p\mid n}(p-1).
$$

每个因子至少提供一个 2。若恰有 15 个素因子，由 $4\mid\varphi(n)$ 可知 $n\equiv1\pmod4$，所以这 15 个素数不可能全都除以 4 余 3。其中至少有一个素数除以 4 余 1，又多出一个 2。这样，素因子个数在 15 至 30 之间时都有 $2^{16}\mid\varphi(n)$。再用 $n-1=2\varphi(n)$ 就得到结论。超过 30 个素因子时，仅靠乘积公式已经足够。

## 已有工作和分题

[2017 年的文献](https://imar.ro/journals/Mathematical_Reports/Pdfs/2017/1/12.pdf)将 15 个不同素因子的下界归于 [John Renze（2004）](https://library.wolfram.com/infocenter/ID/5483/)。这里给出该下界的形式化证明，未比较所有已知下界的强弱。

[两个推论](proofs/LehmerCases.lean#L764)对应网站的 [A339907 分题](https://lefttosolve.com/p/oeis-a339907.R1.H1)和 [A215486 分题](https://lefttosolve.com/p/oeis-a215486.R1.H2.R1.H2.R1.H1)，都只覆盖原题的部分范围。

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

[复验脚本](proofs/ReplayLehmer.lean)用 Lean 4.36.0 核对了 11 个目标，在空内核中重放并逐一比对了 11,122 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
