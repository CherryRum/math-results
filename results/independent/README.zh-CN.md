# 十一组独立的 Lean 证明

**Yulin Liu**　[English](README.md)　[素数与排列三则（中英对照）](Three-notes.pdf)

前 3 项为本版新增。每项均可单独下载，在 Lean 4.36.0 下复验。各项证明均不依赖黎曼猜想。表中最后两列分别给出核验的目标数和重放的声明数。不同证明共用部分声明。

| 题目 | 下载 | 目标 | 声明 |
|:---|:---:|---:|---:|
| [连续三个素数给出的余数](prime-remainders/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/prime-remainders-Lean-4.36.0.zip) | 11 | 72,227 |
| [七阶排列的双下降反例](double-descents/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/double-descents-Lean-4.36.0.zip) | 9 | 5,725 |
| [素数与后继数的欧拉函数值](totient-neighbors/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/totient-neighbors-Lean-4.36.0.zip) | 8 | 8,629 |
| [带限函数在区间外的正部积分](fourier/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/fourier-Lean-4.36.0.zip) | 14 | 53,584 |
| [修正欧拉函数方程的参数分类](mandal/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/mandal-Lean-4.36.0.zip) | 7 | 75,228 |
| [佩尔方程的乘数分类](pell/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/pell-Lean-4.36.0.zip) | 8 | 11,546 |
| [两个欧拉函数商的既约分母](denominators/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/denominators-Lean-4.36.0.zip) | 7 | 25,411 |
| [消失矩约束下的三个积分极值](one-moment/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/one-moment-Lean-4.36.0.zip) | 3 | 41,689 |
| [随机拆分中线性恢复的临界长度](marked-cycles/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/marked-cycles-Lean-4.36.0.zip) | 50 | 9,748 |
| [勒默问题中合数反例的必要条件](lehmer/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/lehmer-Lean-4.36.0.zip) | 11 | 11,122 |
| [连续合数的素因子匹配判据](grimm/README.zh-CN.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/grimm-Lean-4.36.0.zip) | 12 | 8,243 |

## 如何复验

安装 Git、elan 和 Python 3.9 或更高版本，将每个 ZIP 解压到单独的目录。进入其中一个目录，依次运行

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

复验下一组时，可以把第一个目录的绝对路径传给 `python3 verify.py`，复用同一份 Mathlib。每组的 `verification.log` 都记录了编译与空内核重放的结果。重放仅允许 `propext`、`Classical.choice` 和 `Quot.sound` 三项公理。

[排版源文件](Three-notes.tex)使用 XeTeX 和 macOS 字体。各证明的来源、许可及辅助工具见分项说明。Lehmer 与 Grimm 两组只证明了文中列出的限制或判据。
