# Where the arguments live

[Home](../README.md) · [Verification](verification.md) · [All modules](modules.csv)

Start with a Lean declaration to see its quantifiers and assumptions. The companion notes record derivations, literature inputs, model choices and sometimes conjectures. A proof of a finite identity can be one step in a longer analytical argument. Only the declaration has the scope of that proof.

## Kinematics

[Volume kernel](../LQG/Kinematics/CubicalVolumeTriangularZeroRank.lean#L9) · [Pair-spin argument](../notes/kinematics/cubical-al-exact-zero-rank-triangular-pair-spin.md)

The Lean file handles coordinate order, lexicographic comparison and a multiplicity estimate. The six-valent volume-kernel rank argument also uses the action of the raising operator in the analytical note. For a short independent example, [the magnetic frame](../LQG/Kinematics/ALRealMagneticFrameObstruction.lean) rules out a continuous binary cost interpolating between different endpoints and computes the angular cutoff integral.

## Canonical dynamics

[Reduced dust interface](../LQG/Canonical/ReducedDustLiteratureInterface.lean#L19) · [Domain assumptions](../notes/canonical-reduced-dust-literature-closure.md) · [Clock test](../notes/canonical-dust-nonflat-dirac-master-tangent-threshold.md)

Self-adjointness, Stone evolution and the ordered continuum estimates enter this interface as input data. The Lean results transport those inputs to pairings and residual estimates. The [nonflat clock module](../LQG/Canonical/CubicDustNonflatDiracMasterTangentThreshold.lean) supplies ranks and translation identities for a tangent calculation. The consequences for the Gaussian clock use the extra high-spin analysis in the note.

## Geometry

[Outer-endpoint correction](../notes/geometry/cp18-outer-endpoint-correction.md) · [Vacuum argument](../notes/geometry/hll-actual-vacuum-outer-bridge.md) · [Lean identities](../LQG/Geometry/HLLActualVacuumOuterBridge.lean#L47)

The far endpoint can change edge colour. In the specified vacuum calculation the two contractions agree by the analytical argument. The Lean cancellation step takes their equality as a hypothesis. This recovers the stated vacuum classification and restricted finite trajectories only. Earlier extrapolations to generic excited states or uniform refinement remain withdrawn.

[Weyl and matter calculation](../notes/geometry/hll-actual-gaussian-current-weyl-regge.md) · [Scaling and trace identities](../LQG/Geometry/HLLActualGaussianCurrentWeylRegge.lean)

The reconstruction concerns a fixed physical size in a semiclassical limit. The full transport and tensor estimates are in the analysis. The Lean module checks scale powers, traces and energy factors.

## Spin foams

[Mixed spin bound](../LQG/SpinFoam/MixedSpinSummability.lean#L30) · [Box estimates](../LQG/Continuum/EPRLFullBoxSpinSummability.lean) · [Full analytical argument](../notes/continuum-eprl-full-box-spin-summability.md)

The first theorem assumes a spin assignment, measurability and the per-face inequality `(p + 1/5) degree > 2`. The finite Freudenthal-box argument uses separate incidence estimates and an external open-vertex bound. See the [summability](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-summability) and [refinement](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-foam-growth) preprints and the [hypotheses for slab pressure](../notes/spinfoam/literature-pressure-interface.md).

[Reflection identities](../LQG/SpinFoam/NativeGlobalAllColorReflection.lean) · [Half-region analysis](../notes/spinfoam/native-global-all-color-reflection.md)

Colouring and parity cancellations are finite. Passing to the complete norm-square sum additionally uses convergence and the specified reflection geometry with vacuum exterior. This gives nonnegativity under the stated assumptions. A strictly positive value requires a surviving half-amplitude.

## Continuum

[Han holonomy, the native Schur rows and the one-sided counterexample](han.md)

[Phase pairing](../LQG/Continuum/EPRLSharedPhase.lean#L426) · [Mixed spin derivative](../LQG/Continuum/EPRLSharedPhase.lean#L450) · [All 50 faces](../LQG/Continuum/EPRLSharedPhase.lean#L482) · [Schur response](../LQG/Continuum/EPRLSharedPhase.lean#L529)

A phase on a shared ket enters the dual with the opposite orientation. In the fixed-reference chart the logarithm can be taken consistently near the original kernels. The proof cancels phase terms around each face before differentiating. For background see [Riello, Eq. (2.13)](https://arxiv.org/abs/1302.1781) on the internal coherent resolution and [Barrett et al., §6.1](https://arxiv.org/abs/0907.2440) on Regge boundary states. These two uses of phase choice have distinct roles. See the [verification record](verification.md) for the exact scope.

[Trace counterexample](../LQG/Continuum/ReggeProductEinsteinTensor.lean#L47) · [Placement certificates](../LQG/Continuum/EPRLComplexPlacementQuasisolutions.lean#L61) · [Schwarzschild expansion](../notes/continuum-eprl-complex-placement-quasisolutions.md)

The product example proves a tensor identity and a counterexample directly. In the second example Lean checks a rational centre determinant, perturbation bounds and exponent arithmetic. The order-by-order local residual estimate for fixed L uses a separate analytical construction. It does not imply existence of an exact saddle with the prescribed boundary conditions. The quoted row bounds control the largest entrywise complex 1-norm in each row.

## Cosmology and perturbations

[Clock domain](../LQG/Phenomenology/SolvableClockLogDomain.lean#L22) · [Gowdy estimates](../LQG/Phenomenology/GowdySchemeAAdaptiveMourre.lean) · [Gowdy spectral argument](../notes/phenomenology/scheme-a-gowdy-adaptive-mourre-spectrum.md)

The logarithmic-moment theorem concerns the specified evolving ket at nonzero time. The Gowdy module provides weighted-flow inequalities. The spectral interpretation relies on the accompanying argument.

[Massive scalar](../LQG/Phenomenology/HybridInflatonFullRenormalizedSpectralCompletion.lean) · [Analysis](../notes/phenomenology/hybrid-inflaton-full-renormalized-spectral-completion.md) · [Operator domains](../notes/kinematics/hybrid-ms-full-uv-literature-applicability.md)

The finite identities and spectral-tail estimates support a construction of a signed quadratic form. A common form domain by itself does not identify a self-adjoint joint constraint or its physical zero spectrum.
