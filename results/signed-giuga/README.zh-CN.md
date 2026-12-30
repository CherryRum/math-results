# 从 Lehmer 的约数计数到 Giuga 数与 Erdős 第 313 题

[English](README.md)　｜　刘玉林　｜　2026 年 12 月 30 日　｜　供独立复核　｜　[英文推导](paper/SignedGiuga.pdf)　[LaTeX 源码](paper/SignedGiuga.tex)　[Lean 核验日志](logs/replay.log)

**最值得复核的推论是两类整数的计数可以低于平方根量级。** 现已写完纸面推导，关键的有限步骤通过 Lean。最终渐近上界仍需核查，本文不主张首证。

## 1　问题从哪儿来

对正整数 $n$，将其不同素因子的倒数相加，记为 $S(n)$。对两个固定的符号 $e=1,-1$，分别数有多少个合数使 $S(n)-e/n$ 为整数。

| 情形 | 例子 | 与公开问题的联系 |
|---|---|---|
| $e=1$ | $1/2+1/3+1/5-1/30=1$ | 30 是弱 Giuga 数。满足这条等式还不足以成为 Giuga 素性猜想的反例 |
| $e=-1$ | $1/2+1/3+1/7+1/42=1$ | 若整数值为 1，就是初级伪完全数的方程。Erdős 第 313 题问这种解是否有无穷多组 |

[Hexagon 2612.00263 定理 1.3](https://hexagonmath.org/pdf/2612.00263v1#page=2) 给两种符号各自的计数上界 $O(\sqrt x)$。[Grau 与 Sánchez Galán 的定理 1](https://arxiv.org/pdf/2612.08266#page=2) 也给出弱 Giuga 数的平方根上界。两篇文章里另有更强的上界，适用于满足更多限制的数，不能直接替换上面两类对象。

[Erdős 第 313 题](https://www.erdosproblems.com/313) 给定不同素数组成的非空有限集合 $P$，问是否有无穷多对 $(m,P)$ 满足
$$
\sum_{p\in P}\frac1p=1-\frac1m,\qquad m\ge2.
$$
令 $d=\prod_{p\in P}p$。等式左边通分后的分子对每个 $p\in P$ 的余数都是 $d/p\not\equiv0\pmod p$，故最简分母是 $d$。右边的最简分母是 $m$，所以 $m=d$。由此每个 $m$ 唯一确定 $P$。唯一素数解是 $m=2$。对其余解，可直接使用 $e=-1$ 的计数。[Lean 证明](lean/Erdos.lean)与[公开定义](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/313.lean#L36)一致。

## 2　为什么能用原来的 Lehmer 工作

旧方法按素因子从小到大相乘，记录乘积第一次超过某个阈值的素数 $q$。这里要数长度为 $Y$ 的区间内的解，取阈值 $\sqrt Y$，写成 $n=dqm$，其中 $d\le\sqrt Y<dq$。原来针对 Lehmer 方程的同余式不能直接套用。新的联系如下。

1. 对任意 $p\mid n$，有 $n/p\equiv e\pmod p$，所以 $n$ 无平方因子。令 $A(d)=\sum_{p\mid d}d/p$。在 $d\mid n$ 时，$A(d)(n/d)\equiv e\pmod d$，且 $A(d)$ 与 $d$ 互素。固定 $d$，所有可行余因子 $n/d$ 都在同一剩余类里。
2. 固定任意一个参考解 $dR$。对其余解取 $z=(dm-e)/q$，它是正整数。由 $R\equiv qm\pmod d$ 和 $e^2=1$ 得
$$
(q+edR)z+e=d(m+eRz),\qquad
m+eRz\equiv m(1+eqz)\equiv0\pmod d.
$$
于是所有这些点 $(q,z)$ 满足同一条同余式
$$
\boxed{(q+edR)z\equiv-e\pmod{d^2}},\qquad 0<zq^2<2n.
$$
3. 选定 $q$ 后，两个候选解的差必须是 $(dq)^2$ 的倍数。由于 $(dq)^2>Y$，区间内至多有一个。这样按横坐标计数就不会漏掉同一横坐标对应的多个解。
4. 将上述关系代入已有的行列式定理，从相邻的 $q$ 中挑出足够多的点，就能证明行列式必为零。它迫使这些点落在一条低次数的代数曲线上。再用多项式整除限制剩余点数。这一步的有限代数部分可以复用原仓库。

一个可手算的例子是取 $n=30,e=1,d=2,q=3,m=5$，参考解可取 $dR=30$。此时 $z=3$，$(q+edR)z+e=100$ 确实是 $d^2=4$ 的倍数。

## 3　候选加强与边界

固定 $e$，记 $W_e(x)$ 为不超过 $x$ 的上述合数个数。论文草稿的全局推论是存在常数 $c>0$ 使
$$
W_e(x)\ll \sqrt x\exp\left(-c[\log x\,(\log\log x)^2]^{1/3}\right).
$$
这个因子比任意固定次的 $1/\log x$ 衰减得更快，但不能改写成某个固定 $\delta>0$ 的 $O(x^{1/2-\delta})$。若推导全部成立，就还能推出
$$
\sum_{n\in\mathcal G_e}\frac{1}{\sqrt n}<\infty,
\qquad\mathcal G_e=\{n:\ n\text{ 是合数且 }S(n)-e/n\in\mathbb Z\}.
$$
只知道 $O(\sqrt x)$ 无法直接推出上式。平方数的计数也是平方根量级，但其平方根的倒数之和就是调和级数。反过来，上式收敛也不能推出只有有限多个解。

草稿还给出长度 $X\exp(-L/(24M))\le Y\le X$ 的区间 $(X,X+Y]$ 的相应上界，其中 $L=\log X$，$M=\lfloor(L/\log L)^{1/3}\rfloor$。[Yi Yu 的预印本](https://doi.org/10.5281/zenodo.24720979) 则针对给定公因子、限定素因子个数的任意长度区间。两个范围各有用途。该文也有 $1+Y/D^2$ 这一项，本次没有把它作为新发现。

## 4　哪些已经通过 Lean

| 文件 | 已核验的内容 |
|---|---|
| [Divisor](lean/Divisor.lean)　[Density](lean/Density.lean) | 两个符号的无平方因子性、余因子同余、约数间隔覆盖 |
| [Window](lean/Window.lean)　[Transfer](lean/Transfer.lean) | 参考解给出的统一平移、新的模 $d^2$ 同余、纵坐标上界、行列式消失的充分条件 |
| [Recover](lean/Recover.lean)　[Counting](lean/Counting.lean) | 由邻近分数的间距恢复因子、每个 $q$ 至多一个解、带公因子的区间计数 |
| [Erdos](lean/Erdos.lean) | 整数性与同余式等价、Erdős 313 解对与分母的对应、素数边界 |
| [原仓库的行列式模块](lean/ConjectureLab/LehmerTotient/InverseGraph.lean)　[多项式模块](lean/ConjectureLab/LehmerTotient/PolynomialCenters.lean) | 行列式的整除及大小估计、多项式整除的有限计数 |

Lean 4.36.0 重新编译 7 个原仓库模块及 7 个新模块。33 个新目标和 1 个复用目标的依赖合并后共有 13,359 项，已在空内核重放并逐一比对，只有三项标准公理，未使用 RH。[核验脚本](lean/Replay.lean)

**尚待验证**　英文稿第 2 至 5 节的渐近求和、由矩阵秩构造低高度的整系数多项式、消元后的系数上界、常数分母与非常数分母两支估计，以及所有参数的一致性。第 6 节的级数收敛也只写出了纸面推导。下一轮首先应检查第 5 节给出的 $H^{1-1/400}$ 是否在次数 $32M$ 随 $X$ 增长时仍一致成立。这是平衡分支获得节省的关键。

## 复验

在解压目录运行以下命令。若已有相同版本的 Mathlib 项目，直接运行第三条并在末尾加上该项目路径即可，不必再下载缓存。

~~~sh
lake exe cache get
shasum -a 256 -c SHA256SUMS
bash verify.sh
~~~

外部项目需要包含固定版本 Mathlib，提交号为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。Lean 编译文件输出到临时目录，核验结束后自动清理。解压包不含编译缓存。

原始方法取自本地 `conjecture-lab/research/LehmerTotient/graph/README.md` 和同目录 `box.md`。核验器改自本地 goldbach-local 的 RunTulsiReplay。Erdős 313 题面取自 Formal Conjectures，保留版权说明。OpenAI Codex 协助推导、检索、撰写和形式化。
