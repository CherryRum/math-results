# Eight Lean studies independent of RH · 八组不依赖黎曼猜想的形式化结果

**Yulin Liu** · Lean 4.36.0

Each link leads to a stand-alone package with a statement, assumptions, Lean sources, a pinned Mathlib version and a proof replay log. These eight packages use no RH input. The counts below are sizes of overlapping dependency closures. They are not counts of discoveries.

| Package | Main statement | 主要结论 | Replayed declarations |
|---|---|---|---:|
| [Modified totients](mandal/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/mandal-Lean-4.36.0.zip) | Exact parameter classification for $\varphi^+(n)+q=2p$ and a uniform squarefree count | 方程有无穷多解当且仅当 $q\not\equiv 2\pmod4$ | 75,228 |
| [Bandlimited functions](fourier/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/fourier-Lean-4.36.0.zip) | Optimal exterior positive mass and a sharp critical limit | 半径 $d$ 对应的下确界为 $\max(1-2d,0)$，只在 $d=1/2$ 时取不到 | 53,584 |
| [Lehmer bounds](lehmer/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/lehmer-Lean-4.36.0.zip) | Primality under bounded factor count or bounded size | 满足 $\varphi(n)\mid n-1$ 的合数反例必须超过 $10^{26}$，至少有 15 个不同素因子，且除以 131072 余 1 | 11,122 |
| [Pell multipliers](pell/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/pell-Lean-4.36.0.zip) | A necessary and sufficient condition for uniqueness | $x^2-2y^2=1$ 附加 $\varphi(x)\mid my$ 后，只有 $(3,2)$ 一组非平凡自然数解当且仅当 $4\nmid m$ 且 $6\nmid m$ | 11,546 |
| [Totient denominators](denominators/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/denominators-Lean-4.36.0.zip) | Growth of both reduced denominators | $(n^2\pm1)/\varphi(n)^2$ 的两个既约分母都趋于无穷 | 25,411 |
| [One vanishing moment](one-moment/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/one-moment-Lean-4.36.0.zip) | Three attained primal and dual optima | 余弦、双曲余弦与指数三个核的最优积分和最佳 $L^1$ 逼近公式 | 41,689 |
| [Grimm matchings](grimm/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/grimm-Lean-4.36.0.zip) | A strict total shortfall criterion for Hall’s inequalities | 逐轮删除有独占素因子的行后，总正缺口小于 1 就能匹配。尚未证明所有合数段都满足这个条件 | 8,243 |
| [Marked parts](marked-cycles/) · [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.0.0/marked-cycles-Lean-4.36.0.zip) | A sharp linear recovery threshold in the recursive splitting model | 标记长度上限为 $n-2$ 时最小平均绝对误差为 $1/n$，提高到 $n-1$ 即可准确恢复 | 9,748 |

To check one package with elan, Git and Python 3.9 or later, enter its directory and run `lake exe cache get` followed by `python3 verify.py`. To check a second package without downloading Mathlib again, run `python3 verify.py /absolute/path/to/first/package` from the second directory. The verifier checks the pinned Mathlib revision, rebuilds the supplied proofs and replays the target declarations and their dependencies in a fresh Lean kernel.

每组都可单独复验。进入任意一个子目录，先运行 `lake exe cache get`，再运行 `python3 verify.py`。检查其他目录时，可以在命令后面加上第一个目录的绝对路径，复用同一份 Mathlib 缓存。这里报告的是不同定理各自的依赖规模，不能把它们相加当成独立证明数量。Lehmer 只有部分范围的结论。站点上的整题、分题和外部评审状态须分别核实。

OpenAI Codex assisted in proof development, checking and exposition. The packages preserve individual source acknowledgements and upstream licenses. No claim of priority or peer review is made.
