# 素因子倒数和在实数附近的分布

刘玉林　｜　2026 年 12 月 30 日　｜　[English](README.md)　｜　[核验日志](logs/verification.log)

把一个正整数的每个不同素因子取一次倒数，再相加，记为 $S(n)$。例如 $S(12)=1/2+1/3=5/6$，而 $S(1)=0$。现在给定目标 $x$，只允许误差 $1/\sqrt n$。从 $X$ 到 $2X$，会有多少整数达标？

**最值得核查的现象是，同一分母对应的两个目标，计数也能相差一个量级。** 取 $5/6$ 和 $1/6$。前者能由 $2$ 和 $3$ 两个素因子精确凑成。后者约成最简分数后分母也是 $6$，要求素因子恰好是 $2$ 和 $3$，可它们的倒数和只能是 $5/6$。

## 一　固定目标与移动目标

[英文研究稿，6 页](paper/LocalCounts.pdf)　｜　[LaTeX](paper/LocalCounts.tex)　｜　[有理数情形的独立推导](notes/Rational.md)

令 $D_x(X)$ 表示 $X<n\le2X$ 内满足 $|S(n)-x|\le n^{-1/2}$ 的整数个数，素数也计入。研究稿给出的预测及书面证明如下。

| 目标 | 计数主项或上界 | 原因 |
|:---|:---|:---|
| $0$ | $X/\log X$ | 主要来自素数 |
| $1/2$ | $X/\log X$ | $2^j$ 乘上大素数，所有 $j\ge1$ 合计 |
| $5/6$ | $X/(2\log X)$ | 小素因子为 $2,3$，重复幂的总权重为 $1/2$ |
| $1/6,\ 1/4,\ 1$ | $O(X^{3/4}\log^2 X)$ | 都无法精确取到 |
| $\sqrt2$ | $O(X^{7/8}\log X)$ | 二次无理数的有理逼近下界 |
| $\pi$ | $O(X^{0.965})$ | 使用 [Zeilberger 与 Zudilin 的无理性度量](https://arxiv.org/abs/1912.06345) |

允许误差为 $c n^{-\theta}$ 时，固定 $c>0$ 和 $0<\theta<1$。令 $B_\theta=\omega(1/\theta)/\theta$，其中 $\omega$ 是 Buchstab 函数。对于每个固定实数 $x$，稿件给出

$$
\lim_{X\to\infty}\frac{\log X}{X}D_x(X)=
\begin{cases}
B_\theta/\varphi(d), & x=S(d),\quad d\text{ 为无平方因子正整数},\\
0, & \text{其余情况}.
\end{cases}
$$

这里 $\varphi$ 是欧拉函数。稿件第 1 节还处理 $x$ 随 $X$ 移动的情形，给出统一误差 $O_{\theta,c}(X/\log^2 X)$。第 5 节构造了收敛可以任意慢的无理数。圆周率在这里用于检验有理逼近方法。这个结论没有建立它与素数间隔之间的联系。

**Lean 已复核下列有限定理。** 设 $U,H,Y$ 为正整数，$3(1+\lfloor\log_2 U\rfloor)H^2\le Y$。从 $1\le n\le U$ 中取出所有满足 $|S(n)-x|Y^2\le1/3$ 的数。令 $V=\lfloor U/H\rfloor$，至多去掉 $V(1+\lfloor\log_2 V\rfloor)$ 个数后，其余各数不超过 $Y$ 的素因子集合完全一样，且这些素因子的乘积小于 $H$。当 $V=0$ 时上界取零。见 [RealWindow.dichotomy](proofs/RealWindow.lean)。

关键在于分母。若 $n$ 的不同素因子中有一部分乘积 $W$ 落在 $[H,Y]$，便把这些因子暂时去掉。给定余下的素因子，两个不同候选 $W_1,W_2$ 的倒数和至少相差 $1/(W_1W_2)$，已经大于允许的区间宽度。因此被去掉的部分可以唯一找回。这就限制了需要剔除的数有多少。对剩余的数，同样的间距论证迫使它们的小素因子完全相同。

对于最简分数 $a/b$，是否精确取到只需检查 $b$ 有没有平方因子，以及 $a=\sum_{p\mid b}b/p$ 是否成立。见[判据与分解](proofs/RationalTarget.lean)和[剩余部分的计数](proofs/RationalWindow.lean)。

## 二　到最近整数的距离

[英文研究稿，8 页](paper/Threshold.pdf)　｜　[LaTeX](paper/Threshold.tex)　｜　[正文](notes/Threshold.md)　｜　[附录](notes/Sharper.md)

这一节只数合数。用 $\|y\|$ 表示到最近整数的距离，记

$$
C_A(X)=\#\{X<n\le2X:\ n\text{ 为合数},\ \sqrt n\,\|S(n)\|\le A\}.
$$

落在整数零附近的情形很好理解。素数平方只贡献一个素因子，因此缩放值为 $1$。若 $n=pq$ 且 $p<q$ 是不同素数，则 $\sqrt n\,S(n)=\sqrt{q/p}+\sqrt{p/q}>2$。例如 $77=7\times11$ 的值是 $18/\sqrt{77}$，略高于 $2$。真正要控制的是靠近正整数的那部分。

当 $X\ge64$ 为整数，$0\le A\le2$ 时，Lean 已核验

$$
C_A(X)^4\le5\,760\,000\,X^3(1+\lfloor\log_2(2X)\rfloor)^8,\qquad
3\,000\,000\,C_2(2^{160})<2^{160}.
$$

[一般上界](proofs/Explicit.lean)　｜　[大数推论](proofs/Scale.lean)　｜　[两素因子分类与双边估计](proofs/Threshold.lean)　｜　[唯一性与计数](proofs/Decoding.lean)

Lean 使用有理参数 $a=A^2$。将 $a$ 取为 $4$，利用计数的单调性即可覆盖实数区间 $[0,2]$。大数推论通过精确不等式得到，计算时无需穷举整个区间。

稿件用素数定理推出，对任意固定 $A>2$，

$$
C_A(X)\sim 4\operatorname{arcosh}(A/2)\frac{X}{(\log X)^2}.
$$

附录对 $0\le A\le2$ 给出更强的书面上界 $O(X^{3/4}\sqrt{\log X\,\log\log X})$。这些解析推导仍需独立复核。

## 三　另外两条路线

- [极限分布的集中度](notes/Concentration.md)先固定窗口，再让样本趋于无穷。对 $\sum_{p\mid n}p^{-k}$ 的极限分布，稿件提出长度 $\varepsilon$ 的区间所能包含的最大概率主项为 $k e^{-\gamma}/\log(1/\varepsilon)$。取极限的顺序和第一节不同。
- [带乘子的 Giuga 同余](notes/Weighted.md)及[插值引理](notes/Graph.md)研究 $bS(n)-h/n$ 为整数的条件。Lean 验证了[分母恒等式](proofs/Weighted.lean)、[公共模数](proofs/Spacing.lean)、[统一平移](proofs/Shift.lean)和[无穷素数族判据](proofs/Family.lean)。例如固定 $d>0$ 时，存在任意大的素数 $q$ 使 $n=dq$ 满足条件，当且仅当 $h=bd$ 且 $d$ 的每个素因子均整除 $b$。两份笔记的渐近估计尚待复核。

## 核验范围与复现

Lean 4.36.0 从源码编译了 16 个模块，66 个目标所依赖的 12,339 条声明通过了[空内核重放](logs/verification.log)。仅用到 propext、Classical.choice、Quot.sound。未假设黎曼猜想。两篇研究稿中的渐近式、解析数论输入以及附加笔记中的改进均未完成全篇形式化。本项目未解决 Giuga 猜想，也未确认首证。OpenAI Codex 协助推导、写作与形式化。

安装 Git 和 elan 后在本目录执行

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
bash verify.sh
~~~

如果本地已经有相同 Mathlib 提交号的 Lake 项目，后两行可替换为以下命令以复用依赖。

~~~sh
bash verify.sh /absolute/path/to/project
~~~

基础模块沿用[上一版](https://github.com/CherryRum/math-results/tree/studies-v1.2.0/results/signed-giuga/lean)的 Divisor、Density 和 Recover 中的定义及乘法公式。重放程序改编自 RunTulsiReplay，见[上游许可](LICENSE.goldbach-local)。
