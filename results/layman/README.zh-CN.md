# Sophie Germain 素数绝对差分中的模 12 判据

刘玉林　独立研究者　｜　2026 年 12 月 30 日　｜　[English](README.md)　｜　[核验记录](verification.log)

## 公开问题与结果

若 $p$ 与 $2p+1$ 都是素数，就称 $p$ 为 Sophie Germain 素数。按从小到大的顺序，前几项为

$$
p_0,p_1,p_2,\ldots=2,3,5,11,23,29,41,\ldots
$$

每行相邻两项做一次绝对差，记第 $j$ 行的首项、次项为 $G_j,H_j$，从第 $0$ 行的原数列开始。John W. Layman 在 2003 年提出的 [OEIS A080209](https://oeis.org/A080209) 猜想是所有正阶的 $G_j$ 均为 $1$ 或 $3$。OEIS 的序号从 $1$ 开始，因此条目的第 $j+1$ 项对应这里的 $G_j$。

**无条件限制。** 只要相应输入存在，相邻两个正阶首项就不能同时被 $3$ 整除。因此序列中不会出现相邻的两个 $3$。即便将来发现大于 $3$ 的首项，这个结论仍成立。[Lean 证明](proofs/Pattern.lean)

**模 12 判据。** 对任意长度至少为三的有限前缀，将每个输入替换成它除以 $12$ 的最小非负余数，再做相同的差分。新序列的所有正阶首项必为 $1$ 或 $3$。原前缀满足 Layman 猜想，当且仅当两次得到的全部首项逐个相等。[Lean 证明](proofs/Shadow.lean)

**二的幂次处的约束。** 取 $t=2^m$。若 Layman 猜想在第 $1$ 至 $t+1$ 阶成立，则

$$
\begin{array}{c|l}
p_{t+1}\bmod 12 & \text{结论}\\ \hline
5 & G_{t+1}=1\\
11 & G_t+G_{t+1}=4
\end{array}
$$

第二种情况下恰有一项为 $3$。例如 $t=2$ 时 $p_3=11$，实际 $G_2=1,G_3=3$。[Lean 证明](proofs/Powers.lean)

## 为什么整个输入只需两种余数

除去 $2,3$，这些素数都与 $5$ 模 $6$ 同余。否则 $p$ 或 $2p+1$ 会被 $3$ 整除。令 $a_i=(p_{i+2}-5)/6$，把 $a$ 的第 $j$ 阶差分首项记为 $D_j$。若输入有 $n+3$ 项，对 $1\le j\le n$ 有

$$
H_1=2,\qquad H_{j+1}=|6D_j-H_j|,\qquad G_{j+1}=|H_j-G_j|.
$$

最后一个递推还适用于 $j=n+1$。由此 $H_j$ 模 $6$ 恒为 $2$ 或 $4$。若 $G_j,G_{j+1}$ 都是 $3$ 的倍数，$H_j$ 也必须是 $3$ 的倍数，矛盾。

当 $D_j$ 都是 $0$ 或 $1$ 时，$H_j$ 始终为 $2$ 或 $4$，所以正阶首项满足猜想。反过来，若第 $j$ 阶首次有 $D_j\ge2$，则首次失败恰在第 $j+2$ 阶，且

$$
G_{j+2}=6D_j-H_j-G_{j+1}\ge5.
$$

由同一递推，原条件也等价于对 $2,2a_0+3,2a_1+3,\ldots$ 做差分后每个正阶首项都等于 $1$。这里的输入一般含有合数，经典素数列的 Gilbreath 猜想仍未解决。[等价性及首次失败公式](proofs/Layman.lean)

原输入逐项模 $12$，恰好把 $a_i$ 替换为 $a_i\bmod 2$。绝对差分保留输入间的模 $2$ 同余关系。在尚未失败的各阶，$D_j$ 已是二进制值，故两次变换给出相同的 $D_j$，进而给出相同的 $H_j,G_j$。若 $t=2^m$，对全为奇数的尾部可再用 $H_t+3\equiv p_{t+1}\pmod 4$。这个同余由 $m$ 归纳得到，将输出取值代入即得上表。

## 有限验证与边界

[最终定理](proofs/Result.lean)证明，小于 $36\,257$ 的 Sophie Germain 素数共有 $514$ 个，按递增顺序组成的输入在全部 $513$ 个正阶上均符合猜想。[试除程序](proofs/Sieve.lean)和[正确性证明](proofs/Sound.lean)核对了每个候选数及其次序。对归一化序列做 $73$ 阶差分后整行都不超过 $1$，其后各行自动满足条件。计算用 [decide +kernel](proofs/Certificate.lean) 完成，没有使用外部素数表或原生判定。这个有限检验未证明猜想的全部情形，也不预设这类素数有无穷多个。

Lean 4.36.0 编译了九个证明模块。[核验器](proofs/Replay.lean)在空内核中重放并比对了 11 个目标所依赖的 3,980 条声明，只用到 propext、Classical.choice 和 Quot.sound。计算与重放证书时各需数 GB 内存。

安装 Git、elan 和 Python 3.9 或更高版本后，在本目录运行

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
~~~

如有相同 Mathlib 版本的本地 Lake 项目，可将后两行替换为下列命令。

~~~sh
python3 verify.py /absolute/path/to/lake/project
~~~

本项目沿用 [Gilbreath 等差数列研究](https://github.com/CherryRum/math-results/tree/studies-v1.2.0/results/gilbreath-progressions)中的绝对差分定义和重放程序，详见[上游许可](LICENSE.goldbach-local)。OpenAI Codex 协助推导、形式化、复验及撰写。未确认首证或计算纪录。
