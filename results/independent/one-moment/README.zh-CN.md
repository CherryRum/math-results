# 一个消失矩约束下的三个积分极值

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

设 $I$ 为闭区间，$k$ 为给定的核函数。取实值可积函数 $g$，满足

$$
|g(x)|\le1\quad(x\in I),\qquad
\int_I g(x)k(x)\,dx=0.
$$

在这些约束下，$g$ 的积分最大能有多大？对下面三种核，原问题的最大值等于相应的最佳逼近误差，且等号两边的最值都能取到。

$$
V=\max_g\int_I g(x)\,dx
 =\min_{c\in\mathbb R}\int_I |1-ck(x)|\,dx.
$$

## 三个精确值

[余弦核](proofs/Windows.lean#L124)取 $I=[0,1]$，$k(x)=\cos(Ax)$，其中 $0<A\le\pi$。

$$
V=1-\frac{2}{A}\arcsin\!\left(\frac{\sin A}{2}\right).
$$

[双曲余弦核](proofs/Windows.lean#L156)取 $I=[0,1]$，$k(x)=\cosh(Ax)$，其中 $A>0$。

$$
V=\frac{2}{A}\operatorname{arsinh}\!\left(\frac{\sinh A}{2}\right)-1.
$$

[指数核](proofs/Windows.lean#L180)取 $I=[-1,1]$，$k(x)=e^{Ax}$，其中 $A>0$。

$$
V=\frac{2}{A}\log(\cosh A).
$$

## 等号怎样取得

由消失矩条件，对任意实数 $c$ 都有

$$
\int_I g=\int_I g(1-ck)\le\int_I |1-ck|.
$$

[证明](proofs/Windows.lean#L14)先选分点 $b$，使核函数在左右两段的积分相等，再取 $c=1/k(b)$。让 $g$ 在分点两边分别取 $1$ 和 $-1$，使它与 $1-ck$ 同号。这样既满足消失矩条件，又使上面的不等式取到等号。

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

[复验脚本](proofs/ReplayWindows.lean)用 Lean 4.36.0 核对了 3 个目标，在空内核中重放并逐一比对了 41,689 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
