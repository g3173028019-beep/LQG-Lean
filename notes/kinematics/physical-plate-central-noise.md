[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Shared-edge central fluctuations of a fixed physical plate

Let the same unit square in an analytic coordinate patch be refined into n² physical faces, and let χ(U)=tr(U) in the SU(2) defining representation. Under the Ashtekar–Lewandowski probability μ use
Xₙ=n⁻¹∑_{f} χ(H_f)=2n(1−Dₙ), where Dₙ is the mean normalized Wilson defect. Each H_f is evaluated on the boundary of the actual embedded rectangular face, not on a freshly sampled face variable.

**A Gaussian in distribution, without an underlying limit in probability.** At any one n the n² face holonomies are product normalized Haar by genuine physical edge elimination with free boundary. For arbitrary real weights w_f, write S=∑w_fχ(H_f). Then

    E S² = ∑w_f²,  E S⁴ = 3(∑w_f²)² − ∑w_f⁴,
    |E exp(itS) − exp(−t²∑w_f²/2)| ≤ (t⁴/4)∑w_f⁴.

The Haar character obeys Eχ=Eχ³=0, Eχ²=1, Eχ⁴=2. The quartic value is not guessed from a Gaussian: averaging over the 24 unit quaternion rotations of the binary tetrahedral group gives the exact fourth polynomial moment pointwise, then Haar invariance identifies its group average. The elementary cosine remainder plus a scalar exponential bound give the single-character inequality; a telescoping product with unit-disk factors gives the displayed inequality. In particular E Xₙ⁴=3−1/n² (not exactly Gaussian at finite n), and Xₙ converges **in law** to N(0,1). For uniformly bounded continuous spatial φ, w_f=φ(center of f)/n gives by ordinary midpoint Riemann sums a Gaussian of variance ∫φ². Applying the same statement to finite real linear combinations gives finite-dimensional white noise with covariance ∫φψ. The Riemann-sum / Cramér–Wold specialization is analytic, not a machine claim about distribution-valued tightness.

**Different scales on one connection.** For m≠n, pass to the common grid of denominator mn. A coarse face from either scale is a genuine nonabelian word of m or n elementary segments per side; concatenation respects order, while negative sides invert whole words. The two different side lengths prevent their two pairs of vertical-side column coordinates from coinciding. Thus there is a private vertical unit segment on the first face, traversed once, unused by the second. Integrating over this segment after multiplying its link by the central element −1 flips the first defining trace and fixes the second. It follows that E[χ(H_f)χ(H_g)]=0 for each cross-scale pair, *without* treating the two meshes as independent. The a.e. matrix-to-word evaluation follows by repeated AL subdivision of actual affine subarcs. Consequently E XₙXₘ=0, E(Xₙ−Xₘ)²=2. Since (x−y)⁴≤8(x⁴+y⁴), E(Xₙ−Xₘ)⁴≤48. On writing Y=Xₙ−Xₘ we have pointwise

    96Y² ≤ 96 + Y⁴ + 2304·1_{Y²>1}.

Integration yields μ(|Xₙ−Xₘ|>1)≥1/48 for *every* m≠n. No subsequence of distinct refinements is Cauchy in probability on this AL space. This is consistent with the strong limit of the unscaled defect multipliers Dₙ→I. It is not a construction of a physical four-dimensional curvature field or a dynamics, and no novelty priority has been established.

## Verification tiers

* Fresh native Lean 4.37.1 stock checks: AnalyticMeshWilsonFourthHaar (tetrahedral chart moments), AnalyticMeshWilsonQuarticDesign (full shifted polynomial), AnalyticMeshPlateFourthCumulant (weighted product moment), AnalyticMeshPrivateCenterWilson (genuine private-edge sign), AnalyticMeshAcrossScales (actual common bank private segment), AnalyticMeshPhysicalGridRefinement (coarse boundary walk exact word), AnalyticMeshPlateProbabilityGap (pointwise fourth and event inequalities). Precise stock scopes appear in each module; no full build.
* Written ordinary SU(2)/Haar/AL/integral sources with **pending pinned Mathlib check**: AnalyticMeshRealPlateCharacteristic, AnalyticMeshRealPlateNoise, AnalyticMeshRealPlateDecorrelation, AnalyticMeshRealCommonSubarcs, AnalyticMeshRealPlatePhysicalCross, AnalyticMeshRealPlateFourthMoments, AnalyticMeshRealPlateNoProbabilityLimit. No claim that these have an OLean or that the full functional analysis is kernel verified.
* For the unscaled square, see [actual plate fluctuation and normal limit](physical-plate-fluctuations.md), including the real locally bounded connection transport source AnalyticMeshRealPlateClassical. For the one-resolution free-boundary disintegration and the fixed-boundary exception, see [actual face coordinates](free-boundary-face-holonomies.md). Background, not claims of novelty: Ashtekar–Lewandowski, [Projective techniques and functional integration for gauge theories](https://arxiv.org/abs/gr-qc/9411046); Marolf–Mourão, [On the support of the Ashtekar–Lewandowski measure](https://arxiv.org/abs/hep-th/9403112).
