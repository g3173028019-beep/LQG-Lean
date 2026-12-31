# Loop Quantum Gravity in Lean

[中文导读](README.zh-CN.md) · [Theorem guide](docs/guide.md) · [Verification](docs/verification.md) · [Module index (CSV)](docs/modules.csv) · [Attribution](NOTICE.md)

**6,617 modules · 451,005 source lines · Lean 4.37.1 · Mathlib v4.37.1**

This AI-assisted library studies quantum geometry in three spatial dimensions and one time dimension. It follows the geometry of a spin network into questions about constraint evolution, how curvature is measured, and which continuum conclusions survive refinement. Each result belongs to a specified model.

## Can a vanishing trace hide curvature?

On a product of two cubical spheres, one can choose the two curvatures so that the trace of the Einstein residual vanishes. Its diagonal entries still include **−2 and +2**. This is a small example of what can be lost when a tensor equation is checked through a scalar observable.

[Count the hinges](LQG/Continuum/ReggeCubicalProductHinges.lean) → [Vary the areas](LQG/Continuum/ReggeNariaiStationary.lean) → [Inspect the tensor](LQG/Continuum/ReggeProductEinsteinTensor.lean#L47)

All three modules passed a local Lean check for this release. To reproduce the example from the repository root with the pinned toolchain, run

```sh
lake build +LQG.Continuum.ReggeProductEinsteinTensor
```

## Explore the library

| Area | Topics | Modules | Analysis |
|---|---|---:|---:|
| [Kinematics](LQG/Kinematics/) | SU(2), holonomy, flux and spin networks | [1,383](docs/modules/Kinematics.md) | [499](docs/notes/Kinematics.md) |
| [Canonical](LQG/Canonical/) | Constraints, reference fields and dust clocks | [1,208](docs/modules/Canonical.md) | [492](docs/notes/Canonical.md) |
| [Geometry](LQG/Geometry/) | Area, volume, curvature and matter transport | [879](docs/modules/Geometry.md) | [451](docs/notes/Geometry.md) |
| [SpinFoam](LQG/SpinFoam/) | EPRL amplitudes, summability and reflection | [989](docs/modules/SpinFoam.md) | [376](docs/notes/SpinFoam.md) |
| [Continuum](LQG/Continuum/) | Regge tensors, stationary phase and refinement | [1,150](docs/modules/Continuum.md) | [550](docs/notes/Continuum.md) |
| [Phenomenology](LQG/Phenomenology/) | Loop cosmology, Gowdy and perturbations | [1,008](docs/modules/Phenomenology.md) | [553](docs/notes/Phenomenology.md) |

Each module index links to the exact source. The analysis indexes open **2,921 companion notes**. The [reading guide](docs/guide.md) shows where an argument uses a literature result or a separate analytical estimate.

## When do the spin rows agree?

On the 40 unpinned faces the original Schur response agrees locally exactly when its discrepancy sums to zero around every hinge. The [geometric proof](LQG/Continuum/EPRLHanAgreement.lean#L1513) derives agreement and a uniform fixed-area inverse on a matched Regge family. A [counterexample](LQG/Continuum/EPRLHanObstruction.lean#L529) shows why single-flag conditions alone cannot ensure agreement. [Hypotheses and verification](docs/han.md)

## Scope of the release

The [shared-phase proof](LQG/Continuum/EPRLSharedPhase.lean) checks the 240 wedge incidences of the 50 faces, cancellation in the fixed-reference action and invariance of the reduced Hessian. The [mixed spin row](LQG/Continuum/EPRLSharedPhase.lean#L450) is evaluated on aligned lifts for each of the 40 unpinned faces. See the [Lean record](docs/EPRLSharedPhase.log) and [scope](docs/verification.md).

The project leaves open a general physical state space for the original constraints, a generic curved continuum limit of the EPRL amplitudes, fixed-Planck-scale macroscopic evolution and a full self-adjoint realization of the coupled massive perturbation problem.

**Related libraries** · [AdS/CFT in Lean](https://github.com/g3173028019-beep/AdS-CFT-Lean) · [Shared-Area Quantum Gravity](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity). Neither is a build dependency.
