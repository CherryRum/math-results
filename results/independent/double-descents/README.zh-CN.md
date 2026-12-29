# 双下降排列的比值不等式在七阶时的反例

**Yulin Liu**　[English](README.md)　[Lean 证明](proofs/Zhu.lean)　[核验记录](verification.log)

将 $1$ 到 $n$ 排成一列，从左起第一个位置记为 $1$。若第 $i$ 个数和它左右的两个数满足

$$
w_{i-1}>w_i>w_{i+1},
$$

就称位置 $i$ 为双下降中心。记 $d(n,i)$ 为恰好只有一个双下降中心、且中心在 $i$ 的排列数。例如 $(3,2,1,4,5,6,7)$ 计入 $d(7,2)$。

## 比值的方向

[Christopher Zhu 的猜想 6.3](https://arxiv.org/pdf/1910.12818v2#page=13) 对偶数位置 $2\le i<\lceil n/2\rceil-1$ 提出了以下不等式。

$$
\frac{d(n,i)}{d(n,i+1)}>\frac{d(n,i+2)}{d(n,i+3)}.
$$

取 $n=7$。因为 $\lceil7/2\rceil-1=3$，所以 $i=2$ 正好落在这个范围内。逐一检查全部 $7!=5\,040$ 个排列，得到

$$
\begin{array}{c|rrrrr}
i&2&3&4&5&6\\\hline
d(7,i)&426&363&462&363&426
\end{array}
$$

两边的分母都是 $363$，比较分子就足够了。实际结果是

$$
\frac{426}{363}<\frac{462}{363}.
$$

这一个例子足以否定原猜想中的偶数分支。[Yufeng Liu 的预印本](https://aixiv.online/abs/2612.10947)也指出了同一例外，并讨论了其余情形。本包只核验上述反例。

## 如何核验

[枚举证明](proofs/Zhu.lean#L14)先说明列表包含全部排列，且每个排列只出现一次。随后由 Lean 内核计算五个计数，分别验证交叉相乘后的命题和有理数比值的严格反向不等式。

安装 Git、elan 和 Python 3.9 或更高版本后，在本目录运行

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

可用 `python3 verify.py /absolute/path/to/project` 复用[相同版本的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[检查程序](proofs/ReplayZhu.lean)在 Lean 4.36.0 的空内核中重放了 9 个目标涉及的 5,725 个声明。五个计数的公理依赖均只有 `propext`，完整核验只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

重放程序改编自 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 项目本地版本的 `RunTulsiReplay`，见[许可证](LICENSE.goldbach-local)。OpenAI Codex 协助了形式化、核验和写作。
