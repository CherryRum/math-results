# 带限函数在区间外的正部积分

**Yulin Liu**　·　[English](README.md)　·　[核验记录](verification.log)

设实值函数 $f$ 在实轴上连续、可积，且对某个 $b>1$ 满足 $f(x)=O(|x|^{-b})$。采用傅里叶变换

$$
\widehat f(t)=\int_{\mathbb R}f(x)e^{-2\pi ixt}\,dx.
$$

要求 $\widehat f(0)>0$，并且当 $|t|\ge 1$ 时，$\widehat f(t)=0$。给定半径 $d>0$，我们想知道，区间 $[-d,d]$ 外的正部积分能小到什么程度。

## 最优值与取到等号的条件

分子只计入函数的正部，分母取函数在整条实轴上的有符号积分。记

$$
E_d(f)=\frac{\displaystyle\int_{|x|>d}\max(f(x),0)\,dx}
              {\widehat f(0)}.
$$

[下确界](proofs/Beyond.lean#L72)随半径 $d$ 线性下降，降到 0 后保持不变。

$$
\inf_f E_d(f)=\max(1-2d,0).
$$

当 $0<d<1/2$ 时，[所有极值函数](proofs/Unique.lean#L137)都只差一个正倍数。取下列函数的傅里叶变换，就得到其中一个。

$$
h_d(t)=\sin\!\bigl(2\pi d\max(0,1-|t|)\bigr).
$$

当 $d=1/2$ 时，下确界为 0，[没有函数能取到这个值](proofs/Critical.lean#L28)。

当 $d>1/2$ 时，[一整族函数](proofs/Ray.lean#L20)都能取到 0。它们的积分相同，在频率 $1/2$ 处的傅里叶变换实部却各不相同。

## 临界半径附近

固定 $d=1/2$，把区间外的正部积分压得越低，频率 $1/2$ 处的系数就必须越大。为量化这一点，设

$$
C(\eta)=\inf_{E_{1/2}(f)\le\eta}
\frac{\operatorname{Re}\widehat f(1/2)}{\widehat f(0)}.
$$

对实值函数，频率 $\pm1/2$ 处的实部相等。Lean 定义中取两者的平均值。[上下界与极限](proofs/SharpRate.lean#L164)为

$$
\frac{1}{4\pi\eta}\le C(\eta)\le
\frac{1}{4\pi\eta}+\frac{7}{\pi}
\qquad (0<\eta\le1/4),
$$

$$
\lim_{\eta\downarrow0}\eta C(\eta)=\frac{1}{4\pi}.
$$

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

[复验脚本](proofs/ReplayUpdated.lean)用 Lean 4.36.0 核对了 14 个目标，在空内核中重放并逐一比对了 53,584 个声明。证明只用到 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理，不依赖黎曼猜想。上游代码来源与授权见[英文页](README.md#sources-and-acknowledgments)。

OpenAI Codex 协助编写 Lean 证明、复验和撰写说明。
