# 从区间外的正部积分估计整条信号的偏差

Yulin Liu　｜　[English](README.md)　｜　[五页英文稿](paper/Uniform.pdf)　｜　[离线计算器](https://github.com/CherryRum/math-results/releases/download/studies-v1.6.0/calculator.html)　｜　[Lean 复验包](https://github.com/CherryRum/math-results/releases/download/studies-v1.6.0/Uniform-Lean-4.36.0.zip)

## 先试一个数

取半径 $d=1/4$。把区间 $[-1/4,1/4]$ 外的信号负值全部置零，再积分。符合下文条件的信号，这个积分至少是 $0.5$。如果能保证它不超过 $0.500001$，那么信号与最优解在**任意一点**的绝对误差都不超过 $0.012317678158$。这个误差界在采样点之间和图形范围以外同样成立。[对应的 Lean 算例](Tight.lean)把积分上界作为前提。

下载 HTML 后用浏览器打开即可。默认算例先给出容易记住的 $1/80$，再点击「换用可保证的频谱误差」可得到上面的数。选择误差目标时，页面中的 $\varepsilon$ 指频谱误差，信号误差上界为它的两倍。若只知道积分的近似值，请先加上有依据的误差余量。

## 这个量有什么用

把 $f$ 看作理想双边滤波器的脉冲响应。假设外界干扰只来自 $[-d,d]$ 之外，取值在 $0$ 与 $1$ 之间。要让原点输出升得尽量高，就在 $f(-y)>0$ 的区间外位置令输入为 $1$，其余位置取 $0$。这时的最大上升量恰好是区间外正部积分。知道它离理论下限有多远，就能限制整条响应曲线偏离最优解的幅度。双极性干扰和因果实现需要分别建模。

## 定理与适用范围

设 $f$ 为连续、可积的实函数，总积分为 $1$，在无穷远为 $O(|x|^{-b})$，其中 $b>1$。傅里叶变换取相位 $-2\pi ixt$，在 $|t|\ge 1$ 时为零。允许信号变号，也允许左右不对称。给定 $0<d<1/2$，令

$$
s=\sin(2\pi d),\qquad E_d(f)=\int_{|x|>d}\max(f(x),0)\,dx.
$$

最小值为 $1-2d$。最优函数在 $\pm d$ 处连续延拓为 $1$，其余位置为

$$
g_d(x)=\frac{d\,[\cos(2\pi d)-\cos(2\pi x)]}{\pi s(x^2-d^2)}.
$$

若 $E_d(f)\le U$，取 $D=U-(1-2d)\ge 0$。由 [directStability](proofs/DirectBound.lean) 得

$$
\varepsilon=\frac{6\pi D+\sqrt{(6\pi D)^2+12\pi sD}}{s^2},\qquad
\|\widehat f-\widehat g_d\|_\infty\le\varepsilon,\qquad
\|f-g_d\|_\infty\le 2\varepsilon.
$$

给定允许误差也可以反过来用。[uniformStability](proofs/Stability.lean) 的充分条件是 $D\le\varepsilon^2s^3/[12\pi(1+s\varepsilon)]$。当 $D=0$ 时原信号处处等于最优解。半径靠近两个端点时，这个估计会变松。没有证明常数最优。

证明中先把信号按整数平移后叠加。带宽限制使每个频率只剩两个系数。在 $d$ 和 $-d$ 两侧分别积分，未知的中心项因符号相反而抵消。最后用一个二元线性方程组从积分控制恢复整个频带上的误差。详细推导见英文稿第 2、3 页。

## 手里只有有限读数时

把 $[-R,-d]$ 和 $[d,R]$ 各等分为 $n$ 格，步长 $h=(R-d)/n$。每行填一对中点读数，两列都按横坐标从小到大排列。假设每个读数误差不超过 $\delta$，且 $|x|>R$ 时 $f(x)\le A/x^2$，其中 $A\ge0$。设

$$
Q=h\sum_{i=0}^{n-1}\left[(y_i^-)_++(y_i^+)_+\right]+2nh\delta+2A/R.
$$

- **已知斜率上界。** 若 $|f(x)-f(y)|\le L|x-y|$，[sampledUpper](proofs/FromReadings.lean) 给出 $U=Q+nLh^2/2$。
- **不知道斜率。** 将 $L$ 留空。[slopeFreeUpper](proofs/SlopeFree.lean) 从带宽和采样间隔控制分段误差。用第 4 页的有理下界 $0<r\le s$ 和相应允许超额 $b(\eta)$，取 $m=3.141593\,nh^2$。如果 $m\eta<b(\eta)$ 且 $Q+m(1/r+\eta)\le1-2d+b(\eta)$，则可取 $U=Q+m(1/r+\eta)$。程序自动寻找这样的 $\eta$。
- **判断下一步。** 增加采样点只能减小分段余量。读数误差项 $2(R-d)\delta$ 与尾部项 $2A/R$ 不会因此减小。若这两项占主导，先改进测量或尾部估计。检验没通过只表示当前依据不足。若 $U<1-2d$，输入与前提矛盾。

**采样前先算格数。** 在中点采样模式下，填入半径、截断位置和目标误差，斜率留空。若 $d=1/4$、$R=5/4$、$\eta=\varepsilon=1/160$，则[间距条件恰好等价于每侧至少 19,069 格](proofs/Planning.lean)。这个分界针对上述检验的第一项。第二项还取决于读数和误差，其他方法所需的采样数也可能不同。

有限读数本身无法证明带宽、归一化、衰减和误差假设。程序在本机用有理数做比较，自动搜索以 $10^{-12}$ 为步长的正数。图形只作示意。生成的 Lean 代码以 $E_d(f)\le U$ 为前提，采样推导需另用上述定理。

## 一个不要求带宽的局部估计

有时候只关心原本预期函数由负变正的位置 $a$。在 $[a-\rho,a+\rho]$ 上假设 $|f(x)-f(a)|\le L|x-a|$，其中 $\rho>0$、$L\ge0$。用非负可积函数 $w$ 控制符号出错的部分，左半段要求 $f(x)\le w(x)$，右半段要求 $-f(x)\le w(x)$。若 $\int_{\mathbb R}w\le D$，那么对任意 $0<h\le\rho$ 都有

$$
|f(a)|\le \frac{D}{h}+\frac{Lh}{2},\qquad
|f(a)|\le\sqrt{2LD}+\frac{D}{\rho}.
$$

例如，若 $f(a)>0$，斜率限制使左侧一段的值不能立即降到零，这段面积必须计入 $D$。若 $f(a)<0$，看右侧即可。[contactBound 和 contactSqrt](proofs/Contact.lean) 证明了这两个估计。这里控制的是 $a$ 处的函数值，尚不能据此判断附近必有零点。

## 核验与出处

在本目录执行 `python3 verify.py /匹配版本的Lake工程绝对路径` 可复用已有依赖缓存。全新安装见[英文说明](README.md)。Lean 4.36.0 重新编译了两个算例和全部证明模块。空内核回放比对了 32 个目标涉及的 53,623 项声明，只依赖三项标准公理。[核验日志](logs/verification.log)　｜　[程序测试](logs/software.txt)

[前一篇研究稿](https://github.com/CherryRum/math-results/releases/tag/studies-v1.5.0)讨论多项傅里叶约束。这里固定总积分，给出了可直接代入的逐点误差界。多项约束下重零点的稳定性仍待独立核查。[Malykhin 与 Ryutin](https://www.mathnet.ru/eng/sm8332)和 [Zhu 第 8 节](https://hexagonmath.org/pdf/2701.00495v1#page=22)研究了绝对值积分的集中问题。本文只计算区间外正部。本文为研究稿，未主张首证。OpenAI Codex 参与了推导、证明、检索、编程与撰写。
