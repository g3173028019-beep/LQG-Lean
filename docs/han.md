# Local phase agreement in Lorentzian EPRL

[Home](../README.md) · [Lean log](HanAgreement.log) · [Original definition](../LQG/Continuum/EPRLNativeFaceJet.lean#L533)

The question is whether the spin row calculated from the reduced action differs from the oriented geometric response by a difference of endpoint phases on each of the forty unpinned faces.

## What is proved

* **Exact test.** Each native incidence list forms one oriented cycle of length four or six. A potential exists if and only if the sum of the actual discrepancies vanishes around each cycle. The proof [constructs the potential](../LQG/Continuum/EPRLHanAgreement.lean#L542) and verifies [the equivalence for LocalAgreement](../LQG/Continuum/EPRLHanAgreement.lean#L802). [The sewn spin-row test](../LQG/Continuum/EPRLHanAgreement.lean#L908) is equivalent as well. This uses the original complexified definition. For an imaginary rate the exponential lift is unitary.
* **Geometric sector.** [Han et al., Appendix G, equations G4–G6](https://arxiv.org/pdf/2611.25033#page=37) motivates the argument. A pair of independent spacelike triangle edges transported consistently from one tetrahedron to the next is fixed by the ordered loop. The spinor eigenvalue is real. The unit part of the product of angular factors lies in {+1, −1}. It is locally constant on a continuous branch, so its logarithmic derivative vanishes without choosing a global logarithm. See [edge transport](../LQG/Continuum/EPRLHanAgreement.lean#L727) and [product differentiation](../LQG/Continuum/EPRLHanAgreement.lean#L454).
* **Actual Hessian.** The [original Schur calculation](../LQG/Continuum/EPRLHanAgreement.lean#L1075) splits both real components of the complex stationary lift into angular and boost responses. The [angular theorem](../LQG/Continuum/EPRLHanAgreement.lean#L1233) applies the loop argument. The actual frame Gram derivative supplies the signed boost coefficient. [han_local_agreement](../LQG/Continuum/EPRLHanAgreement.lean#L1513) and [han_physical_inverse](../LQG/Continuum/EPRLHanAgreement.lean#L1545) prove agreement and a uniform inverse of the 340-dimensional fixed-area block on that branch. The inverse result assumes nonzero Immirzi parameter and uses just the 40 spin rows to exclude a radical.

## Exact scope of the geometric input

[ReggeFamily](../LQG/Continuum/EPRLHanAgreement.lean#L1476) quantifies over each Bloch character, optical variation, unpinned hinge and both real components of the Schur lift. [ReggeMotion](../LQG/Continuum/EPRLHanAgreement.lean#L1225) requires the transported spinors to match the original chart in value and first derivative, with a shared oriented spinor and matching spacelike edges near the reference. [FrameMotion](../LQG/Continuum/EPRLHanAgreement.lean#L1365) requires the frame Gram variation of the native edge deformation, stationarity of the projective ray and the selected eigenvalue branch.

These are substantive hypotheses. No construction of this family for every perturbation of a particular independently selected chart is claimed here. The inverse result is conditional on that geometric realization. It does not establish the full Schwarzschild continuation.

## Why the old local assumptions are insufficient

[local_data_insufficient](../LQG/Continuum/EPRLHanObstruction.lean#L529) proves that for any real Immirzi parameter there exist chart data satisfying the stated native frame, unit spin, orientation ratio, closure and five-Gram tests for which LocalAgreement fails. A one-sided change of phase preserves those tests while shifting a spin–shape entry. The [nonzero optical test](../LQG/Continuum/EPRLHanObstruction.lean#L375) detects the difference on [row 6](../LQG/Continuum/EPRLHanObstruction.lean#L449), with zero-based indexing. The two alternatives cannot both obey agreement. The theorem does not claim that the canonical shared lift fails.

## Reproduction

From the pinned project root, run `lake build +LQG.Continuum.EPRLHanObstruction`. This imports the agreement theorem and repaired face-jet module. The [log](HanAgreement.log) records the three module hashes and a separate import audit.
