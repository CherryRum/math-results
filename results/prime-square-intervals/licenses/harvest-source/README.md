# 本地复验所用的上游 Lean 源码

这些依赖由 [verify-run-harvest.sh](../../verify-run-harvest.sh) 在独立目录编译，不加入主仓库的 Lake 依赖。Lean 和 Mathlib 版本都沿用本地项目的 4.36.0。原始文件的 SHA-256 见 [upstream.sha256](upstream.sha256)，其中包括裁剪前的 SmoothExistence.lean。

## 来源和改动

* [S. McColm 的 Guth–Maynard 项目](https://github.com/smccolm/Lean/tree/fded10f393e413f8505b43f41d2e514678446a3c/Riemann%20Zeta/9.%20Zero%20Density%2C%20Large%20Values%20and%20Prime%20Transfer/71%20Guth-Maynard%2C%202026)提供根目录的两个 Lean 文件和 GuthMaynard 目录，采用 [MIT-0](GM-LICENSE)。保留矩阵局部化、均值估计、正负相位转换和相关定义。CompletedZetaSymmetry 改用等式传递，DirichletPolynomial、LargeValuesDefinitions 和 LargeValuesMatrix 调整共轭等式的转换策略，LargeValuesMatrix 同时显式处理子类型基数。MeanValueProof 显式给出区间积分的被积函数，调整导数等式的转换及几乎处处包含关系。去除行尾空白。未引入额外前提。
* [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/4ecb950126c4290293c5662dfe0e884123171df5/PrimeNumberTheoremAnd/SmoothExistence.lean) 提供光滑截断存在性，采用 [Apache-2.0](PNT-LICENSE)。只保留第一个引理 smooth_urysohn_support_Ioo 和需要的 Mathlib 导入。去掉了文档插件和该引理不依赖的部分。

## 验证边界

[RunHarvestInterface.lean](../RunHarvestInterface.lean) 直接引用这些文件里的证明。Statements.lean 中 GuthMaynardLargeValues 是一个命题。完整的 LargeValuesFinal.lean 以及零点密度证明没有收入本目录。from_large_values 仍需传入一个该命题的证明。spectral 和 witness 则只使用了已编译的引理。核查脚本会从空内核重放每个目标的传递依赖，并分别检查实际依赖路径。

后续的 [all-starts-source](../all-starts-source/README.md) 补齐了完整大值定理，[RunAllStarts.lean](../RunAllStarts.lean) 已用该证明解除前提。旧接口仍可单独复验。
