[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual smooth energy filters share the fixed-domain shallow physical waveform

The original shallow 0<a/c<1 mode's [fixed-domain log-window Abel wavefunctional](lqc-fixed-shallow-log-window-rigging-wavefunctional.md) can be strengthened to an actual **vector-valued local spectral tangent** for arbitrary smooth energy profiles, including ordinary Gaussian and one-sided smooth energy measurements. This closes a regulator-shape issue for the true original scalar/volume waveform, not just its positive norm. The fixed domain remains the same, and the original compact-clock input source k and matched wave U are the same. A sharp-window local *strong* vector limit is not inferred merely from scalar positivity or the signed tangent's known probability mass.

Use the previous exact shallow fixed-domain set-up, ν,κ>0, reference A_∞, and input k=C*v with matched actual zero wave U. Let σ_θ denote the [explicit signed spectral tangent](lqc-shallow-signed-threshold-tangents-and-log-rigging.md), with positive Poisson-modulated continuum and negative geometric atom tower; θ_r=θ₀−ν log r is its current actual scale phase. Then for every fixed finite scalar interval I and every smooth compactly supported or Schwartz real/complex function f,

    (1/r) 1_I f(A_∞/r) k
       = − (1/κ) 1_I U ∫ f(E) dσ_{θ_r}(E) + o_{L²(I;K)}(1).

In particular this is a true local wave limit along any convergent phase subsequence; its entire scalar amplitude is explicitly the signed threshold tangent pairing above. It holds for filters testing either energy sign. There is no finite-r atom assumption and no use of a free volume replacement. The amplitude on the right side need not have an ordinary r→0 limit for a generic f; its log phase is exactly the one already detected in the actual unaveraged fixed-domain response.

## Polynomial control of the local resolvent in a complex annulus

Use z=r ζ in a compact complex region with |Re ζ| in a fixed positive bounded annulus and 0<|Im ζ|≤1. Put h=|Im ζ|. The [second-soft-wall, first-true-energy-variation construction](lqc-shallow-negative-tower-physical-wave-synthesis.md) supplies the genuine local resolvent approximation

    1_I R_∞(rζ)k = 1_I(v−V)−λ_{θ_r}(ζ)1_I U + error,

where for Im ζ>0, λ=i(1+R)/(1−R), R=e^{iθ_r}(−ζ)^−iν, and for Im ζ<0 use the conjugate. We now control its error by C_I r^{1/20} h^−N(1+|log r|)^p for some fixed finite N,p, uniformly in this annulus. Here is the additional dependence near the real axis needed to justify smooth spectral filters.

The branch √(−ζ) in the upper half-plane has magnitude bounded above and below on this annulus and real part ≥c h. Standard differentiated modified Bessel expansions on this ray bound any fixed number of logarithmic derivatives at argument magnitude u≥1 by C(1+u)^m exp(−c h u). For each of the finitely many derivatives in the original matching this loses at most a fixed power of h^−1, since the maximum of u^m exp(−c h u) has that power. Small-argument expansions and their first energy variation are uniform there including h→0. Consequently all previous genuine residual estimates, including the spectral term and the second soft-wall displacement, lose at most such a fixed polynomial in h, not an exponential; the same is true after the original Hilbert norm conversion. The right quadrature normalization coefficient is at least c h in magnitude: for negative real parts use 1−|R|≥c h from the lower-cut argument; for positive parts |R| is bounded strictly below one. Its inverse therefore loses at most one more power. The true compact-clock spectral mass bound O_I(s^1/2) then gives ||1_I R_∞(rζ)||≤C_I r^−3/4 h^−1 by the actual central kernel and doubled annuli. Combining with the r^4/5 corrected source residual, the exact graph relation to the defect vector and the local rζ R_∞(rζ)v term gives the displayed polynomial estimate. At finite lower-half ray conjugation gives exactly the same estimate. This proof supplies just the controlled seminorm dependence needed below; it asserts neither upper-plane uniform pointwise convergence at the real line nor bounded underlying spectral densities at its narrow resonances.

## Smooth scaled spectral calculus

For f smooth with compact support in a fixed annulus separated from zero use an almost-analytic extension 	ilde f to the complex plane with compact support in that region of Re ζ and |Im ζ|≤1, chosen order M>N+2. The standard smooth self-adjoint resolvent formula (obtain it by the scalar Cauchy–Green identity and the spectral theorem) is

    (1/r) f(A_∞/r) = (1/π) ∫_ℂ ∂̄	ilde f(ζ) R_∞(rζ) d²ζ.

The derivative |∂̄	ilde f|≤C_f |Im ζ|^M absorbs the entire finite inverse-height loss of the original local resolvent estimate. Thus this is a norm-convergent vector formula on the tested source with a local error O_I,f(r^{1/20}log^p), uniform in its log phase and with constants controlled by finitely many derivative seminorms on the fixed annulus. The real constant v−V contributes zero to the integral, since ∫∂̄	ilde f=0.

The function κ λ_θ(ζ) is precisely the Stieltjes Weyl tangent H_θ of the preceding signed spectral proof. Its regularized positive Stieltjes representation has measure σ_θ; affine real analytic terms or the constant subtraction at infinity likewise integrate to zero against the compact Cauchy–Green test. Applying the scalar resolvent formula to that representation gives (1/π)∫ ∂̄	ilde f λ_θ=(1/κ)∫ f dσ_θ (interchange is legitimate from the high-order zero at Im ζ=0, finite local tangent mass and quadratic inverse tail of the regularized Stieltjes integral). This proves the displayed local vector tangent for annular smooth f. The operator dependence is genuinely inherited from the original graph estimates, not just the scalar spectral-measure inversion.

## The zero-energy filter can include the physical threshold

Choose one smooth dyadic annular partition χ with Σ_m χ(2^−m E)=1 on E≠0 (support both signs away from zero). Let r_m=2^m r and f_m(E)=χ(E)f(2^m E). The spectral identity f(A_∞/r)=Σ_m f_m(A_∞/r_m) holds strongly by bounded spectral calculus and absence of a zero atom. For m≤0 the relevant derivative seminorms of f_m are bounded uniformly, so the annular local vector results show

    ||(1/r_m)1_I f_m(A_∞/r_m)k||≤C_I,f

uniformly for small r. Multiplying by r_m/r=2^m makes their negative-index series locally absolutely summable. Its small-energy tail is uniformly negligible. The tangent measures have exact covariance σ_{θ_r}(2^m B)=2^m σ_{θ_{r_m}}(B), checked separately on the positive log density and negative geometric tower, and the same summable bound for their small-energy contribution. A finite middle sum now proves the desired local formula for arbitrary smooth compact f even at the threshold. For Schwartz f, the derivative seminorms of f_m decay faster than any inverse power of 2^m for m>0. If r_m remains small use the same annular local bound with those seminorms; for the far positive-index tail r_m≥r₀ use ||f_m(A_∞/r_m)||≤sup |f_m| and divide by r. The resulting tail tends to zero by any sufficiently high Schwartz power. This also handles the explicit tangent tail, which has at most linear mass growth. Thus no zero-energy point representative needs to be assigned and no artificial compact truncation of Gaussian filters is made.

## Actual physical preparations and log-rigging consequences

For every nonnegative smooth f having nonzero positive-energy support, its signed tangent weight ∫f dσ_{θ_r} is bounded below uniformly in the log phase, because the positive-band Poisson radius exp(−πν)<1. The true raw scalar probability obeys (1/r)<k,f(A_∞/r)k>=∫f dσ_{θ_r}+o(1) by the actual spectral tangent and its linear tail bounds. Thus relative normalization by that one actual readout yields −U/κ locally on the full r→0 sequence for such filters. For purely negative f the same conclusion holds along phases for which the tangent weight is bounded away from zero; a narrow negative selector may otherwise miss all negative log-tower peaks. The waveform limit itself remains the displayed formula even at vanishing weights.

More importantly for a **fixed-domain physical rigging without any measured scalar/Gram division**, take any smooth nonnegative normalized profile ∫f(E)dE=1, including the conventional ordinary Gaussian. Average its ordinary energy resolution over the natural period P=2atanh(a/c) as before. The tangent log-phase average is exactly (κ/π)dE on both signs. Uniform errors on the bounded scale ratio therefore give the actual local vector limit

    (1/P)∫₀^P 1_I [f(A_∞/(r e^−s))/(r e^−s)] k ds
       → −1_I U/π.

For the countable shallow dilation modes ν_j=jν₁ the same P works for every j, so the result holds coherently for all finite actual mode combinations in one unchanged reference A_∞. For any compact-clock auxiliary test it defines the same original matched zero-wave distribution and positive Gram as the previous fixed-domain log-Abel rigging.

The resulting vectors are genuine normalizable regulated physical states. Write the averaged multiplier on scaled variable E as ar f(E)=P^-1∫₀^P e^s f(e^s E)ds, smooth with the same compact or Schwartz tail class. The signed tangent linear mass bound yields squared vector norm O(1/r) and squared constraint residual O(r). The positive limit ∫ar f dσ_r=κ/π together with a uniform bound on the scaled mass of a sufficiently large compact set (and rapid tails) gives the matching lower O(1/r) norm via Cauchy–Schwarz for ∫ar f² dσ_r. For a finite nonzero mode combination the same argument uses its strictly positive log-window Gram. Thus the normalized vectors' constraint residual tends to zero, and the original local amplitude convergence implies total-variation convergence of actual conditional scalar and geometric volume measurements on every fixed open clock interval. This is an unchanged-domain, actual spectral preparation of the true physical waves for smooth regulator shapes. A discontinuous sharp energy indicator requires another local estimate; the previously proved sharp *scalar Gram* is not silently upgraded to this vector statement.

Lean 4.37.1 LQCExponentialShallowSmoothWindowWaveTangent.lean verifies the exact local error power, scale covariance, positive source normalization and filter energy algebra. Uniform complex-height estimates, smooth spectral calculus and genuine original local waveform limits are analytic.
