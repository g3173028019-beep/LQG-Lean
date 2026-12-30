[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical macroscopic punctures sharpen the full coherent-window compression to J^-13 (all tags and all costs)

This sharpens full-macro-area-window-operator-bound.md in exactly the exterior regime of the curved Regge family: every equatorial puncture dimension and every left/right slice dimension is comparable to the same macroscopic scale J, with fixed positive ratio margins. Fix admissible h_t in [cJ,CJ] for all 24 equator labels. Let P,Q be arbitrary exterior slice-spin Cartesian windows in [cJ,CJ] with respective coordinate widths Δ_L,Δ_R (numbers of colors) and the WHOLE physical invariant tag spaces. The ordinary full Lorentzian band T_h, with all unbounded longitudinal labels, genuine side identities and arbitrary cap entanglement, satisfies
    ||Q T_h P|| ≤ C_(c,C) J^-31 (Δ_L Δ_R)^18 (1+log J)^C0 .
At both standard physical Gaussian widths O(sqrt(J log J)), this is O(J^-13 polylog J). The much stronger power comes from changing the actual root of the Lorentzian vertex estimate and comparing the correct macroscopic puncture scale, not from assuming shape stationarity or deleting high cost. The estimate is uniform in every real γ, including ±137/500. It is an absolute one-band finite-resolution operator bound, not yet a normalization by the unknown full growing-h spectral radius, and does not assert the same upper for unmarked k-band propagation.

## 1. Use the extra side-root choices in the physical 2|3 all-tag map

The preceding genuine all-five-tag 2|3 matrix estimate applies with ANY root in the three-tag side and an opposite matching within the two partition pairs. Its precise root recoupling gain is (max admissible 1/d_s)^1/2, not a tag rank. If a paired root spoke has dimensions d_a,d_b, fusion implies d_a≤d_b d_s and d_b≤d_a d_s. Thus in base-two log units the bonus decay is at least |log d_a−log d_b|/2, and either paired root block may supply it. This uses Σ_s R_s†R_s, whose nonzero singular supports are still disjoint for all root tags; no multiplicity factor is lost by exploiting this bonus.

Write H=log_2 J (all macro h,m_i,n_i differ from H by bounded constants) and r_i=dyadic log of the i-th longitudinal physical dimension of one link triangle. For the ordinary interior side index i on the smaller side, the cap-root estimate gives the negative log operator exponent
    D_i ≥ 2H + (r1+r2+r3+r_i)/2.
BUT we may also choose as root either one of the TWO other side tetrahedra in the larger partition. For root j, j≠i and k the remaining rank, the complementary six K4 links comprise FIVE macroscopic labels and longitudinal r_j; the opposite matching adds TWO macro edges. The two root-spoke pairs are one macro with r_k and one macro with r_i. This yields the additional inequalities
    D_i ≥ (7/2)H + r_j/2 + max(|H−r_i|,|H−r_k|)/2 ,
and its version interchanging j,k. These are valid equally if left or right cap is on the smaller side, and involve the TRUE equatorial h in the complementary K4 (unlike the cap-root choice). Their underlying local op bound is the previous full 2|3 tensor flattening for arbitrary entangled labels, not only fixed tag vectors. Constants from the bounded macro-ratio intervals and logarithmic tails are retained uniformly.

At the source and sink we retain the same valid relocation of ONE side tag as in the preceding bound. Let F be their available exponent. For every i,
    F ≥ D_i − (1/2) min(H,r_j,r_k).
Indeed the moved index is an actual four-leg tetra tag whose maximal dimension is bounded by the smallest incident spin dimension. This source/sink estimate may use whichever i gives the best bound at its physical labels.

## 2. Exact radial deviations, including configurations arbitrarily above OR below the exterior scale

Put s_i=r_i−H, D_i=4H+e_i and F=(7/2)H+f. In log exponent accounting the preceding estimates are equivalent to the following simple linear inequalities (all bounded additive O(1) shape-independent errors can be moved to the prefactor). For distinct i,j,k:
    2e_i ≥ s1+s2+s3+s_i ;
    2e_i ≥ s_j ± s_i,    2e_i ≥ s_j ± s_k ;
    2e_i ≥ s_k ± s_i,    2e_i ≥ s_k ± s_j ;
    2f ≥ 2e_i,            2f ≥ 2e_i−s_j,       2f ≥ 2e_i−s_k .
There is no assumption s_i≥0; degenerate much smaller longitudinal colors are retained. The band-side orientation average still weights 6,10,6 ordinary indices and two exceptional cells per triangle. The per-cell radial shell cost (weight plus spin count) is r_1/3+r_2/2+r_3/3 and the symmetric cap half-face cost 1.5H. The desired margin after subtracting these costs is
    31H/24 + (6e1+10e2+6e3+2f)/24 − s1/3 − s2/2 − s3/3.
The following EXACT inequality is its crucial feature:
    (6e1+10e2+6e3+2f)/24 − s1/3 − s2/2 − s3/3
       ≥ (|s1|+|s2|+|s3|)/6.
It is not guessed from equal-label asymptotics. For each of the eight signs σ_i of the unrestricted deviations add the elementary inequalities σ_i s_i≥0. A nonnegative rational linear combination of the 36 preceding elementary rows and these sign rows gives exactly
    6e1+10e2+6e3+2f−8s1−12s2−8s3−4Σ σ_i s_i ≥0.
The eight explicit certificates have small integer multipliers after clearing denominators 2,4 or 8. MacroBandAllPunctureGain.lean verifies all seven columns of each identity and all sign cases; the independent replay uses only exact integer arithmetic, no optimizer. This is the needed joint radial shell estimate at arbitrary hierarchy, rather than a finite list of equal-scale estimates.

## 3. Actual full cost compression and consequence for normalization

Apply the true operator side gluing as in the previous proof, leaving every cap tag as part of its physical Hilbert space. Each triangle has the same margin result. Summing 24 local radial costs gives exactly 2Σ_x r_x (longitudinal label counting AND face weights) since each physical radial vertex has its correct incidence count. Summing exterior half-face costs gives 36H. What remains is a strict band operator gain of at least
    31H + (1/6) Σ_triangles Σ_x |r_x−H|.
Thus at fixed full m,n labels, include the exterior half-face weights, all radial weights and ALL radial spin labels. On dyadic shells the remaining radial sum is bounded by
    const · J^-31 Σ_(14 radial logs) 2^[−(1/6) Σ_x deg(x)|r_x−H|] · (1+log D)^C .
Every degree is at least four. This series is uniformly summable around the true macro scale H, also for arbitrarily large individual r and for any r that stay microscopic. The logarithmic factor is absorbed at worst into a fixed polynomial in log J, using the uniform margin for the tail. No longitudinal cutoff or phase window remains. Consequently each fixed m,n block of T_h as an operator from the complete left tag tensor space to the complete right tag tensor space has norm ≤C J^-31 polylog J.

For the full Cartesian exterior windows, each left spin support has at most C Δ_L^36 labels and right at most C Δ_R^36, and no further tag counting is necessary. Apply the scalar block-norm matrix bound (or the operator-valued Schur inequality) to get the displayed J^-31(Δ_L Δ_R)^18 polylog; no use of Gauss color-count reductions is even necessary at this improved scale. At coherent widths the J^18 spin-box count leaves the strict J^-13 gain. This is a new rigorous upper on the genuine fixed-macroscopic-puncture **full operator compression**. The argument neither conditions to a particular longitudinal cost nor replaces the side identities by entrywise absolute sums. Every high-cost contribution, including noncompact and nonmetric ones, was included in the operator-norm upper bound.

For example, if a common macroscopic-sector normalization is independently shown to obey ρ_J ≥ c J^(−a) with a<13 (any power margin over logs suffices), the contractively normalized ONE-BAND coherent-window transitions would vanish uniformly as J grows. A common normalization tied to the true nonvanishing vacuum block satisfies this immediately. We have NOT established that lower bound for the collection of growing h sectors in the curved geometric family, and the actual eigenvectors may couple strongly to unobserved slice areas. Thus this is progress towards the true spectral-pressure question, not a claim that the earlier many-near-peripheral-mode necessity has been refuted. One must separately control unobserved intermediate cuts or the global spectral radius before inferring anything analogous about k-band unmarked joint limits.
