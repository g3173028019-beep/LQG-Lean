# EPRL internal face agreement · 31 December 2026

[Theorems and limitations](han.md) · [Compiler output and SHA-256](HanAgreement.log)

Three targeted modules compiled with Lean 4.37.1. Their 45 named axiom reports contain only propext, Classical.choice and Quot.sound. A fresh import of the final module rechecked five endpoints. Eight linter warnings concerned unused tactics or deprecated names. This check used the local dependency closure of the EPRL targets. No aggregate library build is claimed.

# Common phases in the Lorentzian EPRL cell

[Source](../LQG/Continuum/EPRLSharedPhase.lean) · [Local Lean 4.37.1 output and source hashes](EPRLSharedPhase.log) · [Continuum index](modules/Continuum.md)

The local build ran CoherentWedge, LorentzTransport, ProjectivePropagator and EPRLSharedPhase in dependency order. All four completed. The eight named checks in the log report only the standard Lean axioms. The aggregate library was not rebuilt.

* The kernel calculation uses the original coherentKernel. The dual endpoint takes the inverse phase of the ket. The finite product is invariant for arbitrary integer doubled spin. For the continuous-spin action, reference-normalized phases vary continuously near the base point and the reference kernels are nonzero. Working on this neighborhood avoids any global assumption about branches of the complex logarithm.
* The finite incidence definitions in the Cell namespace replay the data and indexing conventions of the [native sewing file](../LQG/Continuum/EPRLNativeSpinPhaseSewing.lean) with the ordering column of the simplex certificates. Lean checks that every one of the 240 occurrences appears exactly once across the 50 faces, and that the two phase-key lists are permutations on each face.
* For arbitrary coherent data, a common change of phase leaves the local action germ unchanged. It therefore leaves its real Hessian and the Schur expression in the same coordinates unchanged. This invariance statement does not require an invertible internal block and does not prove invertibility.
* For aligned lifts, the mixed spin derivative on each of the 40 unpinned faces is expressed through rates of squared norms. The result does not equate the stationary lift of an independently specified local Schur chart with that aligned family. The earlier chart comparison below remains separate.

To reproduce this target from the repository root, use `lake build +LQG.Continuum.EPRLSharedPhase`.

# 31 December · 05:40 update

[Manifest](repair-0540/manifest.json) · [Targeted logs by path](repair-0540/logs.json) · [Index](modules.csv)

491 source and log hash pairs matched the supplied ledger. 471 new files and 20 replacements bring the library to 6,613 modules. Two unverified drafts are excluded. Previous CP18 counts below are historical. There was no full rebuild.

The [former draft](../LQG/Continuum/EPRLNativeFaceJet.lean) was subsequently repaired and verified. The [Han proof and counterexample](han.md) supersede the earlier draft status.

# Verification record · CP18

[Home](../README.md) · [Source inventory](modules.csv) · [Local checks](spot-checks.tsv) · [Original receipts](../notes/FINAL-RECEIPT-AUDIT.json)

## Provenance

The source archive dated 31 December 2026 has SHA-256 `269955eb6452d2cb7498e1b9b294fbaa44974d01efe290822f698552276bf604`. All 10,005 entries listed by its internal checksum manifest matched. This checks internal integrity. The supplied receipt table lists the 6,142 library modules separately from the aggregate import file.

| CP18 source status | Files | Interpretation |
|---|---:|---|
| Current at packaging | 1,143 | The packager found nonempty object files at least as recent as the sources |
| Prior | 4,567 | The source hash matched a historical targeted receipt |
| No match | 432 | Neither record was available |

The 5,710 direct imports of [LQG.lean](../LQG.lean) correspond to the first two rows. Two originally unmatched modules also occur through imports. The local check covered [ReggeNariaiStationary](../LQG/Continuum/ReggeNariaiStationary.lean). [SolvableClockLogDomain](../LQG/Phenomenology/SolvableClockLogDomain.lean) was read at source level. The remaining sources are available for direct import. Import paths were checked statically for missing local names and cycles. No aggregate build was attempted.

## Targeted local checks

Lean 4.37.1 was used on ten distinct files. Five passes overlap prior evidence. Two passes concern originally unmatched modules. This leaves 430 modules without a matching receipt or a successful local run. The original ledger is unchanged. The [release index](modules.csv) uses the published bytes.

| Result | Modules |
|---|---|
| Pass · product geometry | ReggeCubicalProductHinges, ReggeNariaiStationary, ReggeProductEinsteinTensor |
| Pass · certificate or algebra | HLLActualGaussianCurrentWeylRegge, EPRLComplexPlacementQuasisolutions, HybridInflatonOriginalSignedGraphCayley |
| Pass · corrected | ALRealMagneticFrameObstruction |
| Time limit | CurvedStarAreaPeel, CurvedStarBoundaryJet, SeparatedMacroPressure |

The three timeouts concern kernel reductions. No verdict is assigned. Some successful modules emitted linter warnings. The checks used direct Lean invocations and existing local dependencies. No Mathlib cache or build outputs are distributed.

### Release correction

[ALRealMagneticFrameObstruction](../LQG/Kinematics/ALRealMagneticFrameObstruction.lean#L19) now derives the positive factors from both interval inequalities, unfolds the primitive when comparing derivatives, and supplies the continuous denominator explicitly to the inverse-continuity lemma. The theorem statements are unchanged. This is the only edited library source. The original 383,989 module lines become 383,992.

### Trust boundary

Static inspection found no proof placeholders or project axiom declarations. Five modules use `native_decide`, which relies on native evaluation. See the flag in the index and the source files below.

- [EPRLComplexPlacementQuasisolutions](../LQG/Continuum/EPRLComplexPlacementQuasisolutions.lean)
- [EPRLMicroperiodicGaugeSchur](../LQG/Continuum/EPRLMicroperiodicGaugeSchur.lean)
- [EPRLPlacementWardCK](../LQG/Continuum/EPRLPlacementWardCK.lean)
- [ALMActualScalarSecondMacroRefinement](../LQG/Geometry/ALMActualScalarSecondMacroRefinement.lean)
- [KSQSDZeroVolumeTransition](../LQG/Kinematics/KSQSDZeroVolumeTransition.lean)

The analytical notes retain historical research claims. For the outer endpoint, the [corrected scope](guide.md#geometry) takes precedence. Selected standalone certificate scripts accompany the notes as source, with no local execution claim. Runtime helpers, worker logs and intermediate ledgers are excluded.
