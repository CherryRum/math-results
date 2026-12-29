# 两个欧拉函数商的既约分母

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

记 $\varphi$ 为欧拉函数。对每个整数 $n>1$，把下列两个分数约到最简，分别记其正分母为 $d_-(n)$ 和 $d_+(n)$。

$$
\frac{n^2-1}{\varphi(n)^2},
\qquad
\frac{n^2+1}{\varphi(n)^2}.
$$

[两个分母都趋于无穷](proofs/Denominators.lean#L114)。换句话说，先给定任意一个分母上限，只有有限多个 $n$ 能让其中一个分母落在这个上限以内。结论允许分母在相邻两项之间变小。

## 如何从分母反推整数的大小

先固定正整数 $M$，证明在下列任一整除条件下，$n$ 都有一个只依赖于 $M$ 的上界。

$$
\varphi(n)^2\mid M(n^2-1)
\qquad\text{或}\qquad
\varphi(n)^2\mid M(n^2+1).
$$

取 $M$ 为相应的既约分母，整除条件便自动成立。记

$$
R(M)=273\bigl(273\cdot210^4 M^4\bigr)^3.
$$

证明给出的[显式上界](proofs/Denominators.lean#L190)分别为

$$
n\le 2^{2^{8R(d_-(n))}},
\qquad n\le 2^{65d_+(n)^2}.
$$

## 佩尔方程的推论

固定正整数 $m$，设 $n>1$，$D,y$ 为非负整数，且

$$
n^2-Dy^2=\pm1,\qquad \varphi(n)\mid my.
$$

将整除条件平方后，可在上面的论证里取 $M=m^2$。因此，无论 $D$ 怎样变化，[两个方程的第一坐标](proofs/Denominators.lean#L130)都受只依赖于 $m$ 的上界约束。这些上界很大，主要用来证明有限性。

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

[复验脚本](proofs/Replay.lean)用 Lean 4.36.0 核对了 7 个目标，在空内核中重放并逐一比对了 25,411 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
