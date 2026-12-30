# 和集包含于积集时，哪些数可能成为最大值？

[English](README.md)　｜　刘玉林　独立研究者　｜　研究记录，2026 年 12 月 30 日

[原问题第 1 页](https://hexagonmath.org/pdf/2612.05895v1#page=1) · [直接对应题意的 Lean 版本](proofs/Obstruction.lean#L22) · [最终定理](proofs/Scarcity.lean#L131) · [内核重放记录](logs/replay.log)

## 要数的对象

[Toad 猜想 1.2](https://hexagonmath.org/pdf/2612.05895v1#page=1) 问，满足 $A+A\subseteq A\cdot A$ 的非空有限正整数集是否只有有限多个。允许同一个数用两次。令 $M=\max A$，在 $1,\ldots,M$ 中至多漏掉 $t$ 个正奇数。给定整数 $X$，记 $T(X,t)$ 为 $[X,2X]$ 中可以成为这样一个集合最大值的**不同整数**个数，$P(X,t)$ 只计其中的素数。一个最大值有再多种见证也只计一次。

[原文例 1.3](https://hexagonmath.org/pdf/2612.05895v1#page=2) 所列周氏例子有 $M=113$，漏掉的奇数仅为 111。它的最大偶数是 16，在 $(113,129]$ 内恰有一个素数 127，且 $127-16=111$。这个等式说明了每个附近素数如何迫使集合缺少一个奇数。

## 已编译的结论

令 $N=\lfloor\sqrt X\rfloor$，$B=\lfloor N^{0.79}\rfloor+1$。对所有充分大的整数 $X$ 和所有满足 $8t\log N\le N$ 的自然数 $t$，同时有

$$
T(X,t)\le(\lfloor\sqrt{2X}\rfloor+1)B,
\qquad P(X,t)\le(t+1)B .
$$

因此两个界的量级分别是 $O(X^{0.895})$ 和 $O((t+1)X^{0.395})$。这里允许缺失的奇数数目随 $X$ 增长。固定只缺一个奇数时，素数最大值的界是 $2B$。这说明这种高密度集合的候选最大值非常稀少。上界仍随 $X$ 增长，不能推出猜想 1.2 的有限性。

1. **最大偶数不能太小。** 和 $M+M$ 要写成积，故 $A$ 必含偶数，记最大偶数为 $E$。若 $M$ 为奇数，沿用原仓库 [RunKazan.joint](proofs/RunKazanResult.lean) 与 [RunKitaioto.bounds](proofs/RunKitaiotoCut.lean#L47)，在 $8t\le M$ 下有 $M<E^2+2t$。若 $M$ 是偶数则 $E=M$。当 $M\ge16$ 且 $2t\le r=\lfloor\sqrt M\rfloor$ 时，两种情形都给出 $E\ge r$。否则 $E^2+2t\le(r-1)^2+r\le M$。
2. **一个素数对应一个缺口。** 每个 $M<q\le M+E$ 的素数都迫使正奇数 $q-E$ 缺失。否则 $q$ 是和，也必须是积，但 $A$ 的元素都小于 $q$。于是 [Toad.prime_count](proofs/Obstruction.lean#L114) 给出 $\pi(M+r)-\pi(M)\le t$。
3. **素数最大值有更好的界。** 假设两两不相交的稀少窗口 $[M,M+\sqrt M]$ 最多有 $B$ 个。一般最大值按 $M\bmod(\lfloor\sqrt{2X}\rfloor+1)$ 分组，同组窗口不交。素数最大值可改按 $\pi(M)\bmod(t+1)$ 分组。若同组两个素数 $M<M'$ 的窗口相交，$(M,M+\sqrt M]$ 就至少有 $t+1$ 个素数，矛盾。[Toad.transfer](proofs/Forward.lean#L41) 对任意满足该假设的 $B$ 成立。
4. **本地解析证明。** 每个稀少窗口的前 $N$ 个整数至多含 $t$ 个素数，故冯·曼戈尔特函数的素数部分在这里的总权重至多 $4t\log N\le N/2$。由 [by_length](proofs/A111252.lean#L34656) 和 [charge_total](proofs/A111252.lean#L34557)，这样的区间使同一个单调函数至少增加 $N$，而它在整个大区间上的增长至多 $N^{1+0.79}$。分开不相交的窗口，就得到上述 $B$。[Toad.analytic_cap](proofs/Scarcity.lean#L97) 只复用了 A111252 的辅助估计。

## 引用外部文献后的两个纸面推论

**两因子版的更强指数。** 对每个 $\varepsilon>0$，存在 $c_\varepsilon>0$，对充分大的整数 $X$ 和 $0\le t\le c_\varepsilon\sqrt X/\log X$，

$$
T(X,t)\ll_\varepsilon X^{0.57+\varepsilon},
\qquad P(X,t)\ll_\varepsilon(t+1)X^{0.07+\varepsilon}.
$$

[Järviniemi 定理 3.2 式 (3.6)](https://arxiv.org/pdf/2212.10965v2#page=11) 取 $c=1/2,\nu=\varepsilon$。文献处理整数左端点与两两不交的闭区间。其阈值 $d_0\sqrt M/\log X$ 至少为 $d_0\sqrt X/\log X$，可取 $c_\varepsilon=d_0$。所以第三步中可取 $B=\lceil C X^{0.07+\varepsilon}\rceil$。Lean 验证了第三步的有限推导，未形式化这篇外部筛法论文。

**多因子版。** [原文猜想 4.2](https://hexagonmath.org/pdf/2612.05895v1#page=5) 研究全部奇数都保留、每个和由 $h$ 个因子表示时的最大值上界。这里考察允许缺少奇数的版本。对任意固定的 $2\le h\le21$，若采用 [Runbo Li 预印本 v6 定理 1.1](https://arxiv.org/pdf/2407.05651v6#page=2)，则对任意固定 $D>0$，存在 $a_{h,D}>0$，允许缺失至多 $a_{h,D} X^{1/h}/\log X$ 个奇数时，$[X,2X]$ 中这样的最大值至多 $O_{h,D}(X/(\log X)^D)$ 个。

证明取 $R=\lfloor X^{1/h}/3\rfloor$。[Toad.forced_width](proofs/Obstruction.lean#L66) 已在 Lean 中证明，当 $R\le M$、$8t\le M$ 且 $(R-1)^h+2t\le M$ 时，$(M,M+R]$ 至多有 $t$ 个素数。固定一个足够小的正数 $\delta$，使 $\theta=2/43+\delta<1/h$。对 $M<n\le M+\lfloor R/2\rfloor$，区间 $[n,n+n^\theta]$ 落在 $(M,M+R]$ 内。若其中至少一半起点达到 Li 的下界，则双计数得到 $\gg_{h,D} R/\log X$ 个不同素数，因为每个素数至多被 $O_h(X^\theta)$ 个起点计入。因此取 $a_{h,D}$ 充分小，每个这样的 $M$ 必贡献 $\gg R$ 个例外起点。Li 的定理在 $[X,2X]$ 和 $[2X,4X]$ 中给出合计 $O_{h,D}(X/(\log X)^D)$ 个例外起点，而每个起点至多对应 $R$ 个 $M$。相除即得。此推论使用外部预印本，只给出密度结论，不能替代猜想 4.2 的逐点界。

## 复验范围和来源

21 个旧模块逐字取自 goldbach-local 提交 6f452f76a 的 tools/legendre-certificates，新模块为 Obstruction、Forward、Scarcity。发布前从源码重编了这 24 个模块和 A111252，再次完成内核重放。[完整编译记录](logs/rebuild.log) · [版本和源文件核对](logs/versions.log) · [解析源文件和许可](NOTICE.md)

新定理不依赖第三方 RH。Lean 4.36.0 复验检查八条定理依赖闭包，并在空内核重放和逐项比对了 74,410 条声明。脚本仅允许 propext、Classical.choice 和 Quot.sound。首次验证可在本目录执行以下命令，从源码重编全部模块，含 A111252。

~~~sh
lake exe cache get
bash verify.sh
~~~

如已在其他 Lake 项目中安装相同版本的 Mathlib，可改用以下命令。

~~~sh
bash verify.sh /absolute/path/to/lake/project
~~~

未经过独立审稿。本文不主张首证。OpenAI Codex 协助查文献、推导、编写 Lean 证明和整理文字。
