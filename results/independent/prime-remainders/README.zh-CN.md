# 连续素数余数序列中的奇数项

**Yulin Liu**　[English](README.md)　[证明源码](proofs/Parity.lean)　[复验记录](verification.log)

取连续三个素数，前两个相乘，再除以第三个。这样的余数有多少是奇数？

从 $p_0=2$ 开始，依次给素数编号。记最小非负余数为

$$
r_i=(p_i p_{i+1})\bmod p_{i+2}.
$$

在前 $N$ 项中，记奇数项数为 $O_N$，偶数项数为 $E_N$。[Shalom 在 2018 年的提问](https://math.stackexchange.com/questions/2711319/why-this-behaviour-of-primes)涉及这两个数的比值。我们[证明了它的极限](proofs/Parity.lean#L226)。

$$
\lim_{N\to\infty}\frac{O_N}{E_N}=0.
$$

前 5 项是 $1,1,2,12,7$。前 2 项没有偶数，所以从第 3 项开始计算比值。计入[第 5 项](proofs/Parity.lean#L241)后，比值反而增大了。

$$
\frac{O_4}{E_4}=1,\qquad \frac{O_5}{E_5}=\frac32.
$$

## 例外有多少

令 $x,y,z$ 依次为这三个素数。Robert Israel 在 [OEIS A182126](https://oeis.org/A182126) 的注释中指出，$xy$ 和 $(z-x)(z-y)$ 除以 $z$ 所得的余数相同。这就给出[一个判据](proofs/Parity.lean#L103)。

$$
r_i=(z-x)(z-y)\quad\Longleftrightarrow\quad(z-x)(z-y)<z.
$$

后两个素数都是奇数，两个差都大于 1，所以它们的乘积是偶合数。把前 $N$ 项中余数不等于这个乘积的项叫作例外，记其个数为 $F_N$。[奇数项](proofs/Parity.lean#L127)和[素数项](proofs/Parity.lean#L135)都在这些例外之中。

一旦出现例外，就有

$$
z\le(z-x)(z-y)\le(z-x)^2.
$$

于是，首尾两个素数的[平方根至少相差一半](proofs/Parity.lean#L154)。

$$
\sqrt z-\sqrt x=\frac{z-x}{\sqrt z+\sqrt x}\ge\frac12.
$$

把前 $N$ 项的平方根差加起来，中间的项两两抵消，只剩下首尾四项。这样便得到[对每个 $N$ 都成立的上界](proofs/Parity.lean#L169)。

$$
\begin{aligned}
F_N&\le 2\sum_{i=0}^{N-1}\bigl(\sqrt{p_{i+2}}-\sqrt{p_i}\bigr)\\
   &=2\bigl(\sqrt{p_{N+1}}+\sqrt{p_N}-\sqrt3-\sqrt2\bigr)\\
   &\le4\sqrt{p_{N+1}}.
\end{aligned}
$$

由[素数定理](proofs/Parity.lean#L34)可得 $p_{N+1}=O(N\log N)$。因此，奇数项的比例趋于 0，偶数项的比例趋于 1，两者之比也就趋于 0。

这个上界仍允许有无穷多个例外。比值是否从某一项起就不再回升，A182126 中的等式是否从指定下标起恒成立，这两个问题在这里都还没有解决。

## 如何复验

安装 Git、elan 和 Python 3.9 或更高版本。在本目录依次运行

```sh
lake exe cache get
python3 verify.py
shasum -a 256 -c SHA256SUMS
```

如已有[同一版本的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，可以直接运行下列命令，最后一个参数换成相应项目的绝对路径。

```sh
python3 verify.py /absolute/path/to/project
```

脚本核对 Mathlib 版本，使用 Lean 4.36.0 在临时目录编译。[检查程序](proofs/ReplayParity.lean)在空内核中重放 11 个目标涉及的 72,227 个声明并逐项比对，只允许 `propext`、`Classical.choice` 和 `Quot.sound` 三项公理。证明不依赖黎曼猜想。

素数计数引理取自作者本地的 `RunNoriPrimes` 和 `RunNoriIndex`。检查程序改编自同一项目的 `RunTulsiReplay`。相关代码源自 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)，随附 [Apache 许可证](LICENSE.goldbach-local)。OpenAI Codex 协助了证明、形式化、复验和文字整理。
