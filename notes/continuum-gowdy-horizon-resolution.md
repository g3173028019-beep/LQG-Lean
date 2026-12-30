[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# How accurately does a gravitational Cauchy slice determine the fate of one observer?

In the *exact* polarized vacuum Gowdy Einstein system (two spacelike commuting Killing fields), a change of order one in the observed asymptotic Kasner velocity can cost arbitrarily little reduced gravitational energy and can be hidden above every fixed set of measured Cauchy Fourier modes. We compute the sharp finite-band cost. The unperturbed geometry has a locally extendible Milne horizon. The comparison solutions have an actual scalar curvature singularity with central proper-time coefficient 64/27, not just a large coefficient of metric perturbation theory. The gravity is inhomogeneous in every finite experiment. This is a resolution/conditioning result for known classical solutions, not a novel refutation of strong cosmic censorship. For the established polarized singularity/inextendibility theory, see [Chruściel, Isenberg and Moncrief, CQG 7 (1990)](https://doi.org/10.1088/0264-9381/7/10/003); the derivation here asks a different quantitative question.

## Exact instrument mapping finite positive time to the endpoint

Use the metric and vacuum equations in continuum-regge-collision-focus.md, with angular coordinate σ of period 2π and positive areal time t. Write f=P(t₀,·), b=P_t(t₀,·) on a reference slice, t₀>0. The signed logarithmic velocity V=lim tP_t as t↓0 has for each nonzero Fourier mode n the exact Cauchy response
  V_n=t₀[J₀(|n|t₀)b_n+|n|J₁(|n|t₀)f_n].
Indeed the mode basis J₀,Y₀ has time Wronskian 2/(πt); the log coefficient of Y₀ is 2/π. The zero-mode response is t₀ b₀. Equivalently, with the periodic extensions of b and f,
  V(σ)=t₀/π ∫₋₁¹ [b(σ+t₀z)−z f′(σ+t₀z)] dz/√(1−z²).
This follows directly from the angular integral for J₀ and its time derivative with f held fixed. The endpoint record samples the full past causal interval and is not the initial shear at the marked point. The sign presupposes marked transverse rulers; the curvature coefficient below depends only on V².

Use even perturbations about σ=0: at t=t₀ let δP=Σ a_n cos(nσ), δP_t=Σ b_n cos(nσ). They preserve the true residual integrated Einstein momentum constraint ∫P_tP_σ=0, not just the reduced wave equation. The metric factor Λ follows by integrating Λ_σ=2tP_tP_σ, Λ_t=t(P_t²+P_σ²), with one shared choice of normalization. The centre is a timelike geodesic at constant spatial labels by reflection. The homogeneous reference P=log t, Λ=log t is covered locally by a regular flat Milne extension. On the initial slice the scaled true reduced energy H=t₀/(2π)∫(P_t²+P_σ²)dσ has increment
  ΔH=t₀/2 Σ(b_n²+n²a_n²).
The cross term vanishes exactly because the perturbation has zero spatial mean. This is the polarized areal-time Hamiltonian up to a fixed overall convention; it is not the ADM mass of an asymptotically flat universe.

## Exact best possible cost to turn a horizon into a scalar singularity at the marked observer

Keep any previously observed low modes n≤K unchanged. Permit only K<n≤N, and prescribe δV(0)=d. Define
  D_{K,N}=t₀² Σ_{n=K+1}^N [J₀(nt₀)²+J₁(nt₀)²].
Then the sharp cost is ΔH_min=t₀d²/(2D_{K,N}), attained with
  b_n=d t₀ J₀(nt₀)/D_{K,N},     n a_n=d t₀ J₁(nt₀)/D_{K,N}.
This is ordinary Euclidean projection in the *physical energy variables* b_n, n a_n (or complete the square). Each term is strictly positive since J₀ and its derivative cannot vanish together. The complementary Bessel phases give J₀(z)²+J₁(z)²=2/(πz)+O(z⁻²), including values near an individual mode zero. Thus, for fixed K,
  D_{K,N}=(2t₀/π)log N+O_{K,t₀}(1),    ΔH_min~πd²/(4log N).
If K also grows, D=(2t₀/π)Σ_{K<n≤N}1/n+O_{t₀}(1/K). One does not get an order-one change as cheaply by populating a single high frequency. At t₀=1,K=0,d=−1 the finite N=8,64,512 costs are respectively 0.26051536, 0.15589693 and 0.11045520 in this normalization. These numbers illustrate the formula; no numerical inference enters the asymptotic.

For d=−1, the *full* velocity at the centre is exactly zero for every N. The fixed-N developments are finite Bessel sums in P plus the nonlinear metric constraint quadrature, hence exact (not linearized) vacuum solutions. As t↓0 they have P=V log t+U+O(t²(1+|log t|)), with the expansion differentiable as required at each fixed N. At the even centre Λ=V² log t+Λ_c+o(1); the coordinate-to-geodesic proper-time relation there is
  T~[4 e^(Λ_c/4)/(V²+3)] t^((V²+3)/4).
In the orthonormal frame the time derivatives determine the leading curvature; terms differentiated in σ are lower by positive powers of t times logarithms, as in the preceding focus note. The three proper-time Kasner exponents are (V²−1,2(1+V),2(1−V))/(V²+3), and
  lim T⁴ R_abcd R^abcd = 64 (V²−1)²/(V²+3)³ .
This uses the vacuum Kasner identity −16 p₁p₂p₃. In particular the perturbed coefficient is 64/27 instead of zero in flat Milne. Vanishing of this leading coefficient at a *single* point with |V|=1 is not by itself a sufficiency theorem for a regular horizon. The reference geometry is known to extend directly. Each N is held fixed for its endpoint limit; no exchange between endpoint and infinite frequency has been made.

The gravity initial data are close even beyond their wave energy in one respect. By one-dimensional Sobolev on zero-mean shapes, the position field converges uniformly. Integrating δΛ_σ=2t₀[(1/t₀)δP_σ+δP_t δP_σ] around the circle gives a uniform O(√ΔH+ΔH) change of Λ in a common normalization. Thus the *intrinsic spatial metric* initially converges uniformly. The local extrinsic curvature and its derivatives are not required to converge uniformly; no claim of instability in every differentiability norm is made.

## What can still be inferred from finite resolution

For the minimizing packet and each σ≠0 mod 2π, δV(σ) is d times Σ (J₀²+J₁²)cos(nσ) divided by Σ(J₀²+J₁²). For fixed K the numerator stays bounded by Dirichlet summation plus an absolutely summable error, so this tends to zero away from the marked observer. At any fixed finite N the velocity is continuous and the strongly non-Milne value persists in a neighbourhood. These statements do not give an order-one-measure singular core in the limit.

A fixed angular aperture, unlike a point, has finite gain. For a normalized, centred top-hat of width ℓ multiply each response mode by sinc(nℓ/2). The squared gain at unrestricted N (nonzero cosine subspace) is
  D(ℓ)=t₀²Σ_{n≥1}(J₀²+J₁²)sinc²(nℓ/2)
      =(2t₀/π)log(1/ℓ)+O_{t₀}(1)
as ℓ↓0. Split at n≈1/ℓ; use 1−sinc² x=O(x²) below that cut and sinc² x≤x⁻² above. For Cauchy H^(1+δ)×H^δ control with any fixed δ>0 the point gain itself is finite by the extra factor n^(−2δ). Energy-only control bounds the spatially averaged velocity but not the fate of a point observer. Unchanged low reduced wave data are not claimed to fix *all* measurements of the constrained longitudinal metric. The calibrated 24-vertex EPRL tides can read a selected smooth fixed-time geometry as before; this result identifies precisely why a mere energy agreement of source/reconstruction would not certify that its endpoint is a horizon. No unregulated EPRL evolution or quantum singularity resolution is inferred.

Lean checks the finite projection identity for arbitrary lists and the exact denominator-cleared Kasner and curvature algebra. Bessel transfer, sharp asymptotic, nonlinear vacuum solution and endpoint conclusions are analytic.
