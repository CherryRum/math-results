# Guth–Maynard 大值定理的本地编译版

这里的 Lean 代码来自 [S. McColm 的形式化项目](https://github.com/smccolm/Lean/tree/fded10f393e413f8505b43f41d2e514678446a3c/Riemann%20Zeta/9.%20Zero%20Density%2C%20Large%20Values%20and%20Prime%20Transfer/71%20Guth-Maynard%2C%202026)，版本固定为 `fded10f393e413f8505b43f41d2e514678446a3c`，按 [MIT-0](GM-LICENSE) 使用。数学来源是 Guth 和 Maynard 的 [New large value estimates for Dirichlet polynomials](https://arxiv.org/abs/2405.20552)。[原始文件摘要](upstream.sha256) 对应**修改前**的上游源码。下载时也比对了该提交的 Git blob ID。

本目录新增 29 个模块，另复用 [harvest-source](../harvest-source/README.md) 中的 13 个模块，含独立许可的光滑截断引理。两目录配合使用。未修改主仓库的 Lake 配置，未采用上游二进制文件。

## 依赖裁剪与版本迁移

只取足以证明 `guthMaynardLargeValues_native` 的部分。文件名没有变化的模块来自上游同名文件，除下列裁剪外主要差异是 Lean 4.36 的语法和证明步骤。

* `AuxiliaryBounds` 汇集上游 `TypeIIFourthMomentReduction` 第 372–458 行、`ClassicalEndpointSlab` 第 5513–5523 行、`DFIDivisorEpsilon` 第 822–845 行、`DFIEstimates` 第 299–304 行、`DFISourceCutoffs` 第 124–125 行。这些引理只需要 Mathlib。
* `PolynomialPowers` 保留幂次展开所需的有限乘积、支撑和二进分块，另取 `ZeroDetector` 第 67–69 行的约数数量界定义。`ArithmeticCoefficients` 取第 1–201 行，给出约数和分解数量界的证明。`TerminalTypeI` 只取第一个对数相位前缀引理。`HalaszMontgomery` 改为导入 `Statements`。
* 更新乘积单调性、上取整对数、复幂求导、集合上的积分和 Hölder 乘积等引理用法。对定义相等的项使用 Lean 的 `convert!` 和 `simpa … using!`。对大型等式显式指定共同的因子或先重写代数恒等式。部分实数集合标记为 `noncomputable`。不依赖上游的文档插件、零点密度证明或额外假设。

[复验脚本](../../verify-run-all-starts.sh) 将两个目录和本地接口编译到新建的临时目录，结束时清除产物。[内核检查](../RunAllStartsReplay.lean) 逐条核对本地目标的依赖，并重放证明。
