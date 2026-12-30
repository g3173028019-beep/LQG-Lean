[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Resolving the reducible two-flower: an actual charged Bessel area law

## True geometric double limit and outcome

Keep the AL Hilbert space and two-loop Gauss-projected Hall evaluation at *real* SU(2) holonomies from all-graph-hall-area-law.md. The two half-angles θ_i are fixed and noncentral, κ_i=4sin²θ_i. The two axes are separated by γ_s=ξ√s, where s↓0 is the coherent heat time, ξ≥0 fixed. Edge electric weights a,b>0 remain fixed; V=a/κ₁+b/κ₂, η=ξ²/(4V). Optionally place one finite, **integer-spin** static source at the common vertex, in magnetic polarization m along the first axis; |m|≤j. Its charge eigenphase under h=cosφ+iσ_z sinφ is exp(2imφ). The neutral case uses spin zero. For m≠0 take ξ>0; at exactly parallel holonomies the polar evaluation would be identically zero by the stabilizer Gauss constraint.

For each allowed normalized projected state the **two actual private-disk area squares** have joint limit
  (4s J₁²,4s J₂²) ⇒ (X²/a+R²/κ₁, Y²/b+R²/κ₂)
where X,Y are independent standard real Gaussians, independent of R≥0. Its density, up to normalization, is
  r exp(−V r²/2) J_|m|(|ξ|r/2)² dr.
The Bessel zeros arise from coherent angular interference; this is not a positive convex interpolation of the regular and the commuting unconstrained Gaussians.

Limits taken *after* the specified s→0 limit:
- At ξ→∞ the shared VR² tends to χ²₁ for every fixed charge polarization, and the total 4s(aJ₁²+bJ₂²) tends to χ²₃.
- At ξ→0 it tends to χ²_(2|m|+2) in the shared channel and χ²_(2|m|+4) in the total. For m=0 this includes the actual ξ=0 state. For m≠0 it is the limit of **normalized states whose unnormalized projection vanishes**, not a nonzero state at exactly forbidden background. E.g. axial adjoint m=0 gives four total degrees at the commuting center of the comparison; the two vanishing m=±1 polarizations approach six.
- A measurable nonmonotonic feature already occurs with *no matter*. At η=1 the mean of the limiting total 4sH is
    2+2 I₁(1)/I₀(1) < 3
  (about 2.893), below both the irreducible three-mode answer and the exactly commuting four-mode answer. In the power series for 2I₁(1), the kth term is the kth I₀(1) term divided by k+1; the inequality is strict. Thus counting orbit dimensions or taking a classical mixture gives even the mean incorrectly at this genuine √s angular resolution.

## Direct Haar derivation, with full normalization

The squared norm B_m of the projected evaluation is the actual compact Haar commutator integral, now multiplied by ⟨m,D_j(h)m⟩. Write the first axis z and the second (sinγ,0,cosγ), and let h=(h₀,h_x,h_y,h_z) be a unit quaternion. The two squared vector deviations appearing in their group commutators are
  h_x²+h_y²,   (h_x cosγ−h_z sinγ)²+h_y².
Precisely, the scalar part of each commutator is 1−2sin²θ_i·deviation. With iσ_a/2 orthonormal (the SU(2) sphere has radius 2), the distance is 4arcsin(|sinθ_i|√deviation). Parameterize (h₀,h_z)=√(1−h_x²−h_y²)(cosφ,sinφ). Haar on this coordinate disk is exactly dφ dh_x dh_y/(2π²). The first noncentral holonomy pins h_x,h_y=O(√s); away from this tube its compact kernel suppresses the integral. Rescale the two coordinates to √s(x,y). The finite source matrix element tends to exp(2imφ), is bounded by one, and the product of the two true kernels has normal exponential
  exp{−[λ₁(x²+y²)+λ₂((x−ξsinφ)²+y²)]/2},   λ_i=κ_i/a_i.
Use the first noncentral edge to dominate the rescaled integral by a fixed integrable Gaussian; the second heat prefactor is uniformly bounded after removing its power of s. Completing the square and integrating x,y leaves exp[−ξ²sin²φ/(2V)]. Fourier integration in φ therefore gives, at fixed ξ with nonzero leading coefficient,
  B_m ∼ π s^(-2) e^(−η) I_|m|(η) / [√(ab) κ₁κ₂ V].
At ξ=0 with m=0 the same formula agrees with the direct compact stabilizer volume in the arbitrary-graph theorem. At ξ>0 this leading coefficient is strictly positive for every allowed m. In particular B_m/B_0→I_|m|(η)/I₀(η); near ξ=0 it is (η/2)^|m|/|m|! to leading order. When starting with the *normalized unconstrained* graph heat vector and different unit matter polarizations, these norm ratios are also the ratios of success probabilities for true Gauss projection; its common normalization cancels. I₁/I₀ is strictly increasing from zero to one (it is the expectation of cosψ in the e^(η cosψ) circle law, with derivative its positive variance). The transverse angle measured in heat-width units can thus be inferred from neutral-axis versus transverse adjoint preparation, with known a,b and individual angles.

For t₁,t₂≥0 replace a,b by a'=a+2t₁,b'=b+2t₂ *at the same γ_s*. The ratio B_(m,a',b')/B_(m,a,b) is the exact prelimit Laplace transform of 4s J_i². It tends to
  √(ab/(a'b')) (V/V') [exp(−η')I_|m|(η')]/[exp(−η)I_|m|(η)],
where V'=a'/κ₁+b'/κ₂ and η'=ξ²/(4V'). To recognize the normalized common radial variable, integrate the two-dimensional Gaussian Fourier transform against two angular phases of order m:
  ∫₀∞ r exp(−V r²/2) J_m(kr)² dr = V⁻¹ exp(−k²/V) I_m(k²/V).
Indeed the Gaussian transform for two direction vectors gives exp(−k²[1−cos(φ−ψ)]/V); angular projection on both sides yields this identity, with the constant checked at k=m=0. Set k=|ξ|/2. The small- and large-argument asymptotics of I_m now directly give the stated limiting χ² laws via their Laplace transforms. For the mean energy of the crossover states, scaling both edge weights together gives 4+2η[I_m'(η)/I_m(η)−1]. Moment convergence is justified by decreasing both weights slightly in the same exact norm ratio, giving a uniform positive exponential moment. We have not assumed uniformity for arbitrary intertwined rates ξ=ξ_s→0 when m≠0, or extended the result to the full Hamiltonian constraint.

**Scope of verification.** Stock Lean 4.37.1 ALChargedHallReducibleBoundary, SHA-256 b0bfefbd6d11713f6381d1f250d91a1e1af42cc99e2bd3524e37ac048dfb32c5, checks the tilted SU(2) commutator, transverse Gaussian elimination, and for all integer magnetic weights the lack of a Fourier response before |m| insertions and the first nonzero coefficient. The compact heat asymptotic, Bessel identity and probability limits are the above analytical proof, not a fully checked special-function library. Laboratory/continuum dynamics are not invoked. Compare the original projected coherent-state singular overlaps in [Bahr–Thiemann](https://arxiv.org/abs/0709.4636).

