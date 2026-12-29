# 素数及其后继数的欧拉函数值

**Yulin Liu**　[English](README.md)　[Lean 证明](proofs/TotientNeighbor.lean)　[复验记录](verification.log)

从一个素数走到下一个整数，欧拉函数值什么时候会增大？只有从 2 到 3 这一次。对任意素数 $p$，都有

$$
\varphi(p+1)-\varphi(p)
\begin{cases}
>0 & p=2,\\
=0 & p=3,\\
<0 & p>3.
\end{cases}
$$

## 证明

先看最小的两个素数。

$$
\varphi(2)=1,\qquad \varphi(3)=2,\qquad \varphi(4)=2.
$$

若 $p$ 是奇素数，则 $p+1$ 是偶数。从 1 到 $p+1$ 的整数中，只有奇数才可能与 $p+1$ 互素，至多占一半。因此，当 $p>3$ 时，

$$
\varphi(p+1)\le \frac{p+1}{2}<p-1=\varphi(p).
$$

## 原文中的两种函数

[Mandal 论文第 906 页](https://nntdm.net/papers/nntdm-31/NNTDM-31-4-899-907.pdf#page=8)在定理 2.12 前提到，普通欧拉函数值可能在无穷多个素数处增大。按原文所印的式子，这句话不成立。

同页的定理 2.12 和公开问题 6 讨论的是修正欧拉函数。取素数 5，两种函数的变化方向恰好相反。

$$
\begin{aligned}
\varphi(5)&=4>2=\varphi(6),\\
\varphi^+(5)&=5<6=\varphi^+(6).
\end{aligned}
$$

修正欧拉函数的无穷性结论见[公开问题 6 的独立证明](https://github.com/CherryRum/math-results/blob/studies-v1.0.0/results/independent/mandal/proofs/MandalResults.lean#L101)。

原文为 Sagar Mandal 的[《Divisibility and sequence properties of σ⁺ and φ⁺》](https://doi.org/10.7546/nntdm.2025.31.4.899-907)，载于《Notes on Number Theory and Discrete Mathematics》2025 年第 31 卷第 4 期，第 899—907 页。

## 用 Lean 复验

Lean 中的自然数减法会把负的差截为零。证明文件直接比较两个函数值，用 `rise_iff`、`equality_iff` 和 `decrease` 分别处理增大、相等和减小三种情形。定理 `only_two` 进一步证明，满足严格增大条件的素数集合恰为 $\{2\}$。

安装 Git、elan 和 Python 3.9 或更高版本后，在本目录运行以下命令。

```sh
lake exe cache get
python3 verify.py
```

若已有使用[同一版 Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 的项目，可运行 `python3 verify.py /项目绝对路径` 复用缓存。

[复验程序](proofs/ReplayTotientNeighbor.lean)在 Lean 4.36.0 的空内核中重放了 8 个目标所依赖的全部 8,629 个声明，逐项比对均通过。所用公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

重放程序改自本地基于 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 `RunTulsiReplay`，沿用[原许可证](LICENSE.goldbach-local)。OpenAI Codex 协助了形式化、复验和文字整理。
