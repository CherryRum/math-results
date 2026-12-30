# 一类等差数列中素数的前两阶绝对差

[English](README.md)　｜　刘玉林　独立研究者　·　[OEIS A358691](https://oeis.org/A358691)　·　[Lean 定理](proofs/Progression.lean#L106)　·　[复验日志](verification.log)　·　[英文短证](OEIS-note.txt)

## 原问题及两个反例

Clark Kimberling 的 A358691 条目署期为 2022 年 11 月 27 日。[注释中附加猜想（1）](https://github.com/oeis/oeisdata/blob/0511d9a82701173fc7b4e49d4b9794132b657209/seq/A358/A358691.seq#L14-L16)说，对每个正奇数 $k$，把形如 $kj+2$、$j\ge0$ 的素数按大小排列成 $S_k$，依次取相邻两项的绝对差，每行首项组成的 Gilbreath 变换恒等于 $k$。[2023 年存档](https://github.com/oeis/oeisdata/blob/1ebf49cffb4038214cb8afb0d86c310c9aad7dcb/seq/A358/A358691.seq#L14-L16)中已有相同表述。

**这个附加猜想错误。** 原条件包括 $j=0$，所以首个素数是 $2$。变换从第一阶差分开始。记前两个变换值为 $G_1(k),G_2(k)$。

| $k$ | 素数序列开头 | 计算 | Lean 证明 |
|---|---|---|---|
| $7$ | $2,23,\ldots$ | $G_1(7)=21$，因为 $9,16$ 都是合数 | [seven](proofs/Progression.lean#L127) |
| $11$ | $2,13,79,\ldots$ | 连续差是 $11,66$，所以 $G_1(11)=11$，但 $G_2(11)=55$ | [eleven](proofs/Progression.lean#L135) |

第二例同时排除了只要求 $k+2$ 为素数的修正版。以上没有否定经典 Gilbreath 猜想、A358691 主序列的猜测或该条目附加猜想（2）。也不涉及最终是否恒定的问题。

## 强化定理

给定非负整数 $r$，下述性质成立当且仅当 $r$ 为奇数。

> 对任意非负整数 $D,B$，都有奇数 $k>B$ 使得
> $$ G_1(k)=rk,\qquad G_2(k)>Dk. $$

因此可以让第一项恰好正确，同时让第二项偏离任意大的倍数。更一般地，第一项除以 $k$ 后的每一个可能值都能和任意大的第二项倍数同时出现。

**证明。** 必要性来自 $2+rk$ 是大于 $2$ 的素数。充分性只需在任意指定的有限范围 $1\le j\le M$ 内，使 $kj+2$ 仅在 $j=r$ 处是素数。取 $M=D+2r$，则第三个素数 $2+sk$ 的指标满足 $s>M$，所以第二阶差分为 $(s-2r)k>Dk$。

为实现上述构造，固定奇数 $r\le M$。因 $\gcd(2,r)=1$，用狄利克雷定理取素数 $p_0=ur+2>2M+2$。令
$$ Q=\prod_{\substack{1\le j\le M\\j\ne r}}(uj+2). $$
有 $\gcd(p_0,rQ)=1$。的确，$p_0>r$。若 $p_0$ 整除某个因子 $uj+2$，它就整除 $r(uj+2)-j(ur+2)=2(r-j)$，但这是绝对值小于 $p_0$ 的非零整数。

再用狄利克雷定理取素数 $p>p_0+Br$，要求 $p\equiv p_0\bmod rQ$。写 $p=p_0+vrQ$，取 $k=u+vQ$。则 $k>B$，且 $kr+2=p$ 是奇素数，故 $k$ 为奇数。其余指标对应的 $kj+2$ 都有真因子 $uj+2>1$，因为 $k>u$ 且 $Q$ 是 $uj+2$ 的倍数。证毕。

## 验证范围

[Isolated.lean](proofs/Isolated.lean#L31) 证明了只有一个指定位置为素数的构造。[Progression.lean](proofs/Progression.lean) 用 Nat.nth 对所有同余素数严格递增枚举，证明了序列首项、强化定理、两个例子和[原全称命题的否定](proofs/Progression.lean#L153)。基础递推 [AbsoluteDifferences.lean](proofs/AbsoluteDifferences.lean) 来自作者的 conjecture-lab。等差数列素数定理由 [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L463) 提供。

Lean 4.36.0 重新编译三个证明模块。[检查程序](proofs/Replay.lean)在空内核中重放并比对了 11 个目标所涉及的 67,764 条声明，仅依赖 propext、Classical.choice 和 Quot.sound。检查程序改自本地 RunChitaReplay 与 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 本地版本的 RunTulsiReplay，见[上游许可](LICENSE.goldbach-local)。

在 Linux 或 macOS 解压目录中安装 Git、elan 和 Python 3.9 以上版本后运行

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
~~~

若已有相同 Mathlib 版本的 Lake 项目，可把后两行换成以下命令，复用缓存。

~~~sh
python3 verify.py /absolute/path/to/lake/project
~~~

本文不主张首证。OpenAI Codex 协助数学推导、形式化、复验与写作。
