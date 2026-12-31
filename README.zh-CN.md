# 圈量子引力的 Lean 形式化

[English](README.md) · [定理与分析对照](docs/guide.md) · [核验记录](docs/verification.md) · [完整模块索引](docs/modules.csv) · [来源与许可](NOTICE.md)

**6,617 个模块 · 451,005 行模块源码 · Lean 4.37.1 · Mathlib v4.37.1**

这套由 AI 辅助整理的数学库从自旋网络上的量子几何出发，研究如何构造物理时钟、怎样从面积和体积读出曲率，以及有限网格上的结果在什么条件下能用于连续几何。

## 从一个反例开始

若 Einstein 方程残差的迹为零，能否判定张量方程成立？在两个立方剖分球面的直积几何中，可以让两组对角分量分别取 **−2 和 +2**。求迹时它们完全抵消，方向上的残差却依然存在。

[铰链计数](LQG/Continuum/ReggeCubicalProductHinges.lean) → [面积变分](LQG/Continuum/ReggeNariaiStationary.lean) → [张量反例](LQG/Continuum/ReggeProductEinsteinTensor.lean#L47)

三个模块均已在本次发布前独立试跑通过。使用指定工具链，在仓库根目录运行以下命令即可只检查这一例及其依赖。

```sh
lake build +LQG.Continuum.ReggeProductEinsteinTensor
```

## 六个研究方向

| 方向 | 研究内容 | 模块 | 分析笔记 |
|---|---|---:|---:|
| [Kinematics](LQG/Kinematics/) | SU(2)、和乐、通量与自旋网络 | [1,383](docs/modules/Kinematics.md) | [499](docs/notes/Kinematics.md) |
| [Canonical](LQG/Canonical/) | 正则约束、参考场与尘埃钟 | [1,208](docs/modules/Canonical.md) | [492](docs/notes/Canonical.md) |
| [Geometry](LQG/Geometry/) | 面积、体积、曲率与物质流 | [879](docs/modules/Geometry.md) | [451](docs/notes/Geometry.md) |
| [SpinFoam](LQG/SpinFoam/) | EPRL 振幅、绝对收敛与反射 | [989](docs/modules/SpinFoam.md) | [376](docs/notes/SpinFoam.md) |
| [Continuum](LQG/Continuum/) | Regge 张量、驻相与精化 | [1,150](docs/modules/Continuum.md) | [550](docs/notes/Continuum.md) |
| [Phenomenology](LQG/Phenomenology/) | 圈量子宇宙学、Gowdy 和扰动 | [1,008](docs/modules/Phenomenology.md) | [553](docs/notes/Phenomenology.md) |

模块数链接到逐文件核验索引，分析笔记共 2,921 篇。部分物理结论依赖外部解析定理，Lean 覆盖其中的代数推导、有限证书或条件性蕴涵。阅读时请结合[对应说明](docs/guide.md)。

## 什么时候能推出局部相位一致性？

在 40 个未固定面上，局部一致性等价于每个面绕行一周后的总残差为零。[几何分支定理](LQG/Continuum/EPRLHanAgreement.lean#L1513)从匹配的 Regge 运动推出局部一致性与固定面积块的一致逆。[反例](LQG/Continuum/EPRLHanObstruction.lean#L529)证明单个四维单形的局部条件不足以保证这一点。原模型全部扰动是否具备所需的几何实现仍待证明。[定理范围与核验](docs/han.md)

## 如何理解核验范围

[EPRL 共同相位证明](LQG/Continuum/EPRLSharedPhase.lean)已通过 Lean。50 个面覆盖全部 240 次楔关联，使用同一共享相位和反向对偶时，固定参考作用量及消去内部变量后的 Hessian 均不随这种重选相位而变。另对 40 个未固定面积的面，在对齐提升上导出[混合自旋行](LQG/Continuum/EPRLSharedPhase.lean#L450)。见[核验记录](docs/EPRLSharedPhase.log)和[适用范围](docs/verification.md)。
