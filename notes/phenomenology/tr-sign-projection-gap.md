[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual energy-sign projections: one-sided norm continuity, exact sign separation and essential angle

Fix γ and the original 4n operator, β mod π; let Pβ denote its **negative** gravitational spectral projection (the positive scalar-frequency sector has projection 1−Pβ). There is no zero eigenstate. Statements about the norm difference are identical for the two complementary projections. The original negative orthonormal basis has orders bⱼ=b₀+2j>0 and the positive side has the true Stone isometry into L²(dk).

## Quantitative projection estimate away from an entering level
For target β and source σ put Δ=β−σ. On the source negative basis, the exact matrix for (1−Pβ)Pσ, in the β positive spectral coordinate, is, up to removable column signs,
```
 B_{β←σ}(k,j)= (2√2/π) sin(Δ) Nβ(k) √bⱼ/(k²+bⱼ²),
 Nβ(k)²=k tanh(wk)/[sin²β tanh²(wk)+cos²β],     w=π/2 .
```
This is the [actual off-extension Bessel overlap](tr-extension-transfer-preparation.md) at *every* k and order bⱼ, not a bound conjectured from the ultraviolet. The sign factor follows from wbⱼ=π/2+σ mod π. Uniformly in target β, Nβ²≤k coth(wk)≤C(1+k). Assume the retained source bⱼ≥b_*>0, spaced by 2. On 0<k<1 the unsigned operator is uniformly Hilbert–Schmidt, since its squared kernel integrates/sums at most C Σbⱼ⁻³. On k≥1 use the kernel √(kbⱼ)/(k²+bⱼ²), Schur column weight bⱼ⁻¹ᐟ² and row weight k⁻¹ᐟ²:
```
 √k Σⱼ 1/(k²+bⱼ²) ≤ C k⁻¹ᐟ²,
 √bⱼ ∫₁∞ dk/(k²+bⱼ²) ≤ C bⱼ⁻¹ᐟ² .
```
For the discrete sum compare the decreasing function on the order grid with its first term plus half its integral. Thus ‖(1−Pβ)Pσ‖≤C(b_*)|sinΔ| whenever all source orders retained obey that lower cutoff, even when the target approaches vertical. If both order grids are bounded away from zero, interchange β,σ and use
```
 ‖Pβ−Pσ‖=max(‖(1−Pβ)Pσ‖, ‖(1−Pσ)Pβ‖).
```
Indeed (P−Q)²=P(1−Q)P+(1−P)Q(1−P), orthogonal blocks. This proves local operator-norm Lipschitz continuity at every nonvertical β, and also **norm convergence to the vertical projection from the side below**: σ=π/2−wκ has b₀=2−κ, while at β=π/2 the first order is 2. This side's norm does not tend to one. The strict distinction is important because both sides are strongly continuous on each fixed original tape.

## From the newborn side there is a perfectly distinguishing normalizable tape
For σ=π/2+wκ, 0<κ≪1, the negative source contains the unit b=κ newborn e plus the deep closed subspace Q with orders 2+κ,4+κ,…; write also Q for the orthogonal projection. Set P=P_vertical and E=|e⟩⟨e|. As above,
```
 ‖(1−P)Q‖=O(κ),    ‖(1−Pσ)P‖=O(κ).
```
The exact overlap [tower estimate](tr-laguerre-liouville.md) gives ‖EP‖²≤4κ³/3. Therefore ‖(1−Q)P‖≤‖(1−Pσ)P‖+‖EP‖=O(κ); hence ‖Q−P‖=O(κ)<1. The restricted map P:Ran Q→Ran P is bijective: ∥Px∥≥(1−‖Q−P‖)∥x∥ there, so its range is closed; a vector of Ran P annihilating this range has Qy=0, hence must vanish by the same bound. Let g∈Ran Q be the unique solution Pg=Pe. Then v=e−g is nonzero (e⊥Ran Q), Pv=0, Pσv=v. Every vector of Ran Pσ in ker P is a multiple of v, while Ran P in ker Pσ is zero. Moreover ∥g∥≤‖Pe‖/(1−‖Q−P‖)=O(κ³ᐟ²). Thus
```
           ‖P_{π/2+wκ}−P_vertical‖=1   exactly
```
for each sufficiently small fixed κ, not merely in the κ→0 limit. This is a true positive scalar-frequency state for the vertical quantization whose *same* tape is purely negative gravitational in the shifted quantization. It is not generally the newborn itself, since Pe need not vanish. The near-newborn construction depends on κ; it does not violate strong continuity on a **fixed** state. There is no statement that either physical clock evolves a positive state to negative energy.

## What never becomes compact, even away from threshold
For any nonidentical pair of extensions the exact diagonal leak of large source order bⱼ is
```
 ‖(1−Pβ)Φ_bⱼ‖²=4sin²Δ/(π² bⱼ)+O(bⱼ⁻³).
```
Indeed ∫₀∞k dk/(k²+b²)²=1/(2b²); replacing Nβ² by k has an L¹ error in k (bounded at zero, exponential times k in the ultraviolet). Consequently the unweighted cumulative leak of the first M negative gravitational modes grows as (2/π²)sin²Δ log M+O(1). The projector difference is not Hilbert–Schmidt; this is not a divergent return probability for one normalized state.

In fact its **essential norm**, distance to the compact operators, is precisely |sinΔ|. Here are the details rather than inferring noncompactness from a Hilbert–Schmidt failure. Remove finitely many columns and restrict to k≥1; the omitted low-k output is Hilbert–Schmidt by the preceding estimate. Replacing Nβ(k) with √k on k≥1 changes the operator by a Hilbert–Schmidt one: Nβ/√k−1=O(e^(−πk)), and the squared-column sum of k bⱼ/(k²+bⱼ²)² is uniformly bounded for k≥1 (compare it with its order-grid integral or with C k/(k²+bⱼ²)³ᐟ²). Embed ℓ²_j isometrically as constants hⱼ/√2 on cells [bⱼ,bⱼ+2). Multiplication by this embedding's adjoint does not change the nonzero singular spectrum or the essential norm of B. Its kernel is now, modulo compact operators,
```
 (2/π) sinΔ · √(kb)/(k²+b²),     k≥1, b≥b_start>0 .
```
Indeed the piecewise constant sampled value differs in Hilbert–Schmidt norm by at most the fixed mesh times the L² norm of the b derivative: |∂ᵦA|≤(5/2)A/b, ∫₀∞A(k,b)²dk=1/(2b). Thus the squared derivative is integrable on b≥b_start. Under *unitary* logarithmic changes of variables in both spaces (including the square roots of the Jacobians), this becomes half-line truncations of convolution with sinΔ/[πcosh(x−y)]. The full L¹ norm of the positive kernel 1/(πcosh) is 1, giving the upper bound. For the essential lower bound take normalized plateaux L⁻¹ᐟ²1_[L²,L²+L]. They tend weakly to zero; each fixed translate differs from them by o(1) in L². Integrate this estimate against the kernel (dominated by 2/(πcosh)), so convolution reproduces these plateaux up to o(1) despite both half-line cutoffs. No compact perturbation can remove this norm. Apply the two orthogonal blocks of (P−Q)² in the Calkin norm (or the elementary singular-value identities for T*T) to obtain
```
                     ‖Pβ−Pσ‖_ess=|sin(β−σ)|.
```
Thus a pair of arbitrarily close but distinct extensions can have small *essential* angle while a single isolated entering direction has exact norm gap one. Sharp sign splitting is generally not a trace-class comparison, even though the resolvent difference is rank one and smooth compact energy responses admit the [relative trace formula](tr-relative-spectral-trace.md).

**Verification boundary.** The explicit transfer matrix comes from the analytic calibrated Stone/Wronskian proof. Schur, unitary interpolation, the closed-range inversion, the high-order essential limit and the operator-norm conclusions above are given with mathematical proofs, not billed as a fully kernel-checked continuum theorem. No measurement of an actual astronomical system or Fock-space extension is asserted.

Stock Lean 4.37.1 ThiemannProjectionDefect 57e859ff25f178406f86d3e62fdd8aea17eda8c4813e76dd447b5537c0a71294 checks uniqueness of the compensated graph along the true deep-sector isomorphism, normalized overlap and the decisive factor in the logarithmic kernel.
