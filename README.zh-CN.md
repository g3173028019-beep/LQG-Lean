# 圈量子引力的 Lean 形式化

[English](README.md) · [定理与分析对照](docs/guide.md) · [核验记录](docs/verification.md) · [完整模块索引](docs/modules.csv) · [来源与许可](NOTICE.md)

**6,142 个模块 · 383,992 行模块源码 · Lean 4.37.1 · Mathlib v4.37.1**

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
| [Kinematics](LQG/Kinematics/) | SU(2)、和乐、通量与自旋网络 | [1,349](docs/modules/Kinematics.md) | [499](docs/notes/Kinematics.md) |
| [Canonical](LQG/Canonical/) | 正则约束、参考场与尘埃钟 | [1,129](docs/modules/Canonical.md) | [492](docs/notes/Canonical.md) |
| [Geometry](LQG/Geometry/) | 面积、体积、曲率与物质流 | [845](docs/modules/Geometry.md) | [451](docs/notes/Geometry.md) |
| [SpinFoam](LQG/SpinFoam/) | EPRL 振幅、绝对收敛与反射 | [868](docs/modules/SpinFoam.md) | [376](docs/notes/SpinFoam.md) |
| [Continuum](LQG/Continuum/) | Regge 张量、驻相与精化 | [993](docs/modules/Continuum.md) | [550](docs/notes/Continuum.md) |
| [Phenomenology](LQG/Phenomenology/) | 圈量子宇宙学、Gowdy 和扰动 | [958](docs/modules/Phenomenology.md) | [553](docs/notes/Phenomenology.md) |

模块数链接到逐文件核验索引，分析笔记共 2,921 篇。部分物理结论依赖外部解析定理，Lean 覆盖其中的代数推导、有限证书或条件性蕴涵。阅读时请结合[对应说明](docs/guide.md)。

## 如何理解核验范围

CP18 原包有 5,710 个模块匹配定向核验记录。发布前另选 10 个文件局部试跑，7 个通过，3 个超时。两组记录有重叠，详情见[核验说明](docs/verification.md)。本次没有全量重编译。

原约束的一般物理态空间、一般弯曲背景上的 EPRL 连续动力学、固定普朗克尺度的宏观传播、非均匀有质量扰动与无界背景的联合自伴实现，仍保留为开放问题。
