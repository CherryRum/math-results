# 带欧拉函数整除条件的佩尔方程

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

给定非负整数 $m$，求满足下列条件的整数 $x>1$、$y\ge0$。

$$
x^2-2y^2=1,\qquad \varphi(x)\mid my.
$$

无论 $m$ 取何值，$(3,2)$ 都是解，因为 $\varphi(3)=2$。问题在于什么时候还会有别的解。

## 乘数分类

[分类定理](proofs/Pell.lean#L167)证明，$(3,2)$ 是唯一解的充要条件为

$$
4\nmid m\qquad\text{且}\qquad 6\nmid m.
$$

若 $m$ 是 4 或 6 的倍数，只用下面[两组解](proofs/Pell.lean#L158)就能说明唯一性失效。

- 当 $4\mid m$ 时，取 $(17,12)$。此时 $\varphi(17)=16$，它整除 $4\times12$。
- 当 $6\mid m$ 时，取 $(99,70)$。此时 $\varphi(99)=60$，它整除 $6\times70$。

这两组例子足以完成乘数分类，可能还有其他解。

反过来，若 $m$ 既非 4 的倍数，也非 6 的倍数，[唯一性证明](proofs/Pell.lean#L118)先对佩尔方程的解做[半指标分解](proofs/ConjectureLab/LehmerTotient/PellHalf.lean)，再利用[乘法阶的限制](proofs/ConjectureLab/LehmerTotient/PellOrder.lean)排除其余情形。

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

[复验脚本](proofs/ReplayPell.lean)用 Lean 4.36.0 核对了 8 个目标，在空内核中重放并逐一比对了 11,546 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
