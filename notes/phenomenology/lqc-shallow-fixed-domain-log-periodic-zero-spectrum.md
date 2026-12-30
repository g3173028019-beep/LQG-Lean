[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine fixed-domain ordinary threshold need not converge: shallow exponential LQC

For the full original positive-volume negative-exponential LQC constraint at 0<ρ=a/c<1, including the shallow illustrated scalar potential λ_s=1, there are now explicit actual fixed compact-clock sources and fixed real self-adjoint domains whose **ordinary uncalibrated two-sided group average at zero has no limit**. Its Abel density has a nonzero, nonconstant asymptotic periodic function of log ε. The same sources in the corresponding matched domain have zero response. In the rank-one reflection family the true conditional phase distribution rotates in log ε instead of selecting a limiting phase. This is not obtained from the free massless cone alone: the nonreal-energy trial is corrected at the true moving soft wall, matched to the previously constructed *actual* scalar zero solutions, and its residual in the original Hilbert graph is small enough to force the true full-line Weyl response. No claim of a literature error or of all fixed domains following this law is made.

## 1. Set-up and the genuine past zero modes

Use the exact sine-to-optical transformation from [the full shallow equation](lqc-shallow-actual-optical-energy.md): t=φ=−T, x≥0, true angular field u solves

    (C−z) u=0  ⇔  u_tt−A u_xx−A_x u_x/2+z u=0,
    A=1+[q/(4c²)]e^(−2aT) cosh²(cx).

The original number Hilbert pairing differs from the optical L²(dx) pairing by the controlled derivative form of [the exact norm identity](lqc-shallow-physical-volume-norm.md). In particular for smooth endpoint-odd fields at fixed T,

    ||f||_K ≤ const (||u||_{L²(dx)}+||u_x||_{L²(dx)}).

The same estimate applies to the actual constraint residual or scalar-clock derivative when expressed in this coordinate; the transform, including its derivative correction, is independent of t.

Write σ=√(1−ρ²), η_*=atanh ρ, choose an integer j≥1 and ν=π j/η_*>0. In the free part x/T≤ρ of the true expanding cavity use Milne coordinates

    s=√(T²−x²),      ξ=atanh(x/T),
    ∂_T²−∂_x²=∂_s²+s⁻¹∂_s−s⁻²∂_ξ².

The original [all-order matched shallow scalar modes](lqc-negative-exponential-shallow-global-dilation-modes.md) give exact complex zero wave F_+ with leading optical profile s^{iν} sin(ν ξ), and F_−=conj(F_+), after dividing the previous mode by 2i. Both have normalizable right tails and strong physical graph regularity at every finite scalar clock. In the outer region their asymptotic expansion is the free separated wave in T±x with descending integer powers. In the inner region y=x−ρT near the wall they use the genuine polynomial-in-T inverse expansion in the coordinate

    Z(y)=(cσ)^−1 arsinh[σ exp(−cy)/√K₀],
    K₀=q/(16c²),    Z(y)=−y/σ+C₀+O(e^{2cy}) as y→−∞,
    C₀=(cσ)^−1 log(2σ/√K₀).

The earlier theorem proves matching to arbitrary finite order, all needed spatial/clock derivatives on the overlap and arbitrary polynomially small error of the true solution in original K. Its first nonzero inner coefficient is the linear harmonic function of Z matching the true outer slope (the outer first correction supplies the corresponding constant shift). These are established genuine massless modes.

Set U=Re F_+, V=−Im F_+ (fixing the sign so the earlier nonzero current W(U,V)=κ>0). Then F_+=U−iV and F_−=U+iV. Let ζ be a smooth real scalar cutoff turning on the right tail at one fixed finite interval. Put w=ζ U, v=ζ V, h=C*w, k=C*v; these are fixed real compact-clock sources. Choose a real self-adjoint reference A_∞ containing w (as in the shallow construction); v is not in its domain by the nonzero current. Use the actual rank-one family B from the [genuine global defect identity](lqc-phase-averaged-uncalibrated-zero-rigging.md) with ℓ(u)=<v,A_∞u>−<k,u> and ℓ(w)=κ. Its defect at z is g_z=v−R_∞(z)(k−zv), m(z)=ℓ(g_z−v), Im m(z)>0 in the upper half-plane. Crucially the earlier actual shallow spectral proof gives ||R_∞(iε)k||=O(ε^−1/2) even without any Weyl limit; absence of zero atom and the resolvent bound give ||g_±iε||=O(ε^−1/2). The real family A_t determined by ℓ(u)=t b for u+b v includes the matched w-reference and v-domain at t=0.

## 2. Nonreal-energy radial wave and the true boundary correction

Put μ=√ε, z=iε and w_ε=√(−iε)=μ e^{−iπ/4} (the symbol w_ε is a scalar and not the cutoff vector w). In the outer approximate free cone 0≤x≤ρ T, the decaying radial wave is

    O_ε(T,x)=K_{iν}(w_ε s) sin(ν ξ).

It solves the free nonreal-energy equation exactly and satisfies the two free Dirichlet walls. We retain rather than impose the original soft wall. The standard [modified Bessel connection and small-argument series](https://dlmf.nist.gov/10.27.E4) give

    K_{iν}(w_ε s)=α_ε s^{iν}+β_ε s^−iν+O((μ s)²),
    α_ε=(1/2)Γ(−iν)(w_ε/2)^{iν},
    β_ε=(1/2)Γ(iν)(w_ε/2)^−iν.

The error and each fixed logarithmic derivative are uniform for μs≤1 on this fixed ray because ν>0 and the two nonresonant power series converge; |α_ε|,|β_ε| are fixed nonzero constants. At μs≥1 the [large complex-argument expansion](https://dlmf.nist.gov/10.40.E2) bounds the Bessel function and each fixed number of its logarithmic derivatives by a polynomial times exp(−C μs). In particular in the entire region 0≤x≤ρ T, each fixed total T,x derivative of order p of O_ε is O(T^−p), uniformly for μ small, including μT large. Multiplication by any fixed power of μT has the same bound when needed at large μT. For small μT the difference from the massless α,β combination has the sharper O(μ² T^{2−p}) derivative bound.

The true outer slope at x=ρT is

    L_ε(T)= ∂_x O_ε(T,ρT)
           = [ν(−1)^j/(T σ²)] K_{iν}(w_ε σ T).

To match the actual wall, correct the outer field by −σ C₀ L_ε(T) γ(x/T), where γ is any fixed smooth function with γ(0)=0, γ(ρ)=1 and fixed bounded derivatives on the outer interval. On the inner region take instead

    I_ε(T,y)=−σ L_ε(T) Z(y).

This is zero at the actual b=0 Dirichlet wall (Z=0), matches the leading y slope, and gives exactly the displaced outer boundary constant −σ C₀ L_ε. Thus the static soft-wall displacement is retained; imposing a sharp wall at y=0 without this correction would leave a residual too large for the spectral comparison. Both fields remain true smooth endpoint-odd angular data at fixed T (Z is smooth odd at b=0, and the correction may take γ odd near x=0).

Glue the inner and corrected outer fields smoothly on −2R(T)≤y≤−R(T), R(T)=K log T with K sufficiently large fixed. At large T the splice keeps x>0 and x<T. Let Ψ_app denote the resulting actual number-space comparison. Its source in (C−iε) has **original** K norm bounded uniformly in μ by

    ||(C−iε) Ψ_app(−T)||_K ≤ C T^−2 (1+log T)^p,

for some fixed p. Here are the detailed estimates.
* On the outer region A−1 and its fixed derivatives are O(T^−M) for arbitrarily large fixed M on choosing K, since y≤−R(T). The radial part solves the free equation. Its added displacement has second derivatives O(T^−3) and |z times the displacement|≤C T^−3 uniformly (use the Bessel large-argument bound for the factor (μT)^2). The same holds after one spatial derivative with an extra inverse T. Outer interval length is O(T), so the K residual bound from it is O(T^−5/2), or smaller for the optical coefficient error.
* In the true moving-wall coordinates the limiting wall operator is exactly U_ZZ=U_TT+2ρ γ_w(Z) U_TZ for z=0, with γ_w bounded; add z U on the right to test nonreal energy. I_ε has I_ZZ=0, and its remaining source and its x derivative are bounded by C(T^−3(1+Z)+T^−2) for y between −2R(T) and a fixed positive number. Beyond that the source and derivative decay like exp(−cy), since Z and γ_w do so. The actual-minus-wall coefficients and their derivatives are uniformly O(e^−2aT), even at x→∞, as computed in the shallow proof. Therefore the inner residual and its x derivative have L²(dx) norms O(T^−2 (1+log T)^{3/2}), with the precise logarithmic exponent inessential.
* In the overlap Taylor expansion of the corrected outer field in y gives L_ε y−σ C₀ L_ε+errors O(T^−2(1+|y|)^2). The inner asymptotic linear polynomial is precisely the same. Their difference and clock/spatial derivatives through the needed third order are bounded by that error, with the expected differentiated Taylor powers and exponentially small wall tails. The derivatives of the splice with respect to x or fixed original t cost at most a constant (indeed O(1/R) for the first), so the commutator source and one x derivative obey T^−2 (1+log T)^p over the overlap length O(log T). The exact K norm bridge above then gives the displayed bound.

For every fixed μ>0 the approximation and its scalar derivative decay exponentially in T (with polynomial factors) on the whole half-line, by s≥σ T in the outer part and the same Bessel decay in L_ε. Thus the past trial is genuinely auxiliary-square-integrable in scalar time and has legitimate strict cutoff derivatives. No free packet with an unbounded physical potential tail is used.

## 3. Match to the true zero waves at a power-separated clock

Take T_m=μ^−4/5, so μ T_m→0. For T between T_m and 2T_m, compare Ψ_app to the actual original zero solution F_ε=α_ε F_+ + β_ε F_−. In original number norm the difference and its scalar derivative obey

    ||Ψ_app−F_ε||_K = O(T^−1/2 + μ² T^{5/2}),
    ||∂t(Ψ_app−F_ε)||_K = O(T^−3/2 + μ² T^{3/2}).

Logarithmic factors in the smaller remainders are harmless. Here is why the genuine zero-mode matching gives this precision. In the bulk y<−R(T) the true zero wave's all-order matched expansion agrees with its outer expansion whose difference from the leading free wave is O(T^−1), with first fixed-clock or spatial derivative O(T^−2), and next mixed derivative O(T^−3). This includes the previous matching transition at −√T: choose the finite order high enough, use the nonzero static shift C₀ in the inner asymptotic polynomial, and note that beyond −K log T its polynomial tail error is smaller than any fixed required power by choosing K. Our Bessel outer differs from the same leading α,β free combination by O(μ² T²) and derivative O(μ² T), plus its added outer shift O(T^−1) and derivative O(T^−2). The interval length O(T) and the K norm bridge give exactly the stated bulk scales. In the remaining inner/overlap region the true zero wave's leading term is −σ times its free outer slope times Z, the identical coefficient construction used above. The next terms are O(T^−2 polylog T) (and same bound after a fixed-clock derivative and one x derivative) at y≥−2R(T), since the finite higher inner polynomial terms have degree bounded by their inverse-T order and Z=O(log T). They decay exponentially at y→∞. The Bessel slope differs from its α,β massless slope by O(μ² T) there, multiplying Z and its bounded derivatives. These localized errors contribute at most O(T^−2 polylog T+μ² T polylog T) to the K norms, both smaller than the broad bulk bounds above. The already proved true zero-wave approximation contributes O(T^−3) in K for the field and its clock derivative, also negligible. This argument uses the actual all-order construction for the two zero waves, not just their leading dilation asymptotic without derivative control.

Now smoothly glue Ψ_app on T≥2T_m to F_ε on T≤T_m, with cutoff derivatives O(T_m^−1) and O(T_m^−2). The result ψ_ε is an element of the actual full-line maximal graph, with original residual

    ||(C*−iε)ψ_ε||_H
       = O(T_m^−3/2 (log T_m)^p + T_m^−2 + μ² T_m)
       = o(μ).

Indeed the far-past residual squared is integrable with the first scale, the cutoff derivative source from the two preceding difference estimates costs T_m^−2+μ² T_m after integration over clock interval length T_m, and the remaining exact massless wave has residual −iε F_ε. Its H norm over the whole unsuppressed past T≤2T_m is O(T_m), by the actual leading ||F_ε(−T)||_K=O(√T); its right tail contributes O(1). The last residual is therefore O(μ² T_m). With this power choice the exponents are 6/5,8/5,6/5 of μ respectively.

The matching coefficient of V in the exact right tail is b_ε=i(β_ε−α_ε); it is bounded away from zero since |β_ε|/|α_ε|=exp(−πν/2)<1. Normalize the entire trial by b_ε, still denoting it ψ_ε. Then its full true right wave equals V+λ_ε U, with

    λ_ε=i(1+r_ε)/(1−r_ε),     r_ε=β_ε/α_ε.

It follows that ψ_ε−v−λ_ε w is in Dom C_min: its future support vanishes, its past field and derivative have the stated exponentially decaying auxiliary norms for every fixed ε (cut it off at arbitrarily large past T with graph error tending to zero), and on bounded scalar intervals its strict true angle-volume data allow the original volume cutoff and scalar mollification in minimal graph norm. Hence ψ_ε−v∈Dom A_∞, with ℓ(ψ_ε−v)=κλ_ε exactly.

## 4. True Weyl limit comparison and observable bare nonconvergence

By the preceding graph membership the actual defect vector satisfies

    g_{iε}=ψ_ε−R_∞(iε)(C*−iε)ψ_ε.

The boundary error is controlled with the *actual source's* spectral bound, not with an uncontrolled division of the residual by ε:

    |m(iε)−κλ_ε|
       = |ℓ(R_∞(iε)(C*−iε)ψ_ε)|
       = |<g_−iε,(C*−iε)ψ_ε>| = o(1).

By the explicit radial connection coefficients,

    r_ε = [Γ(iν)/Γ(−iν)](w_ε/2)^−2iν
        = R exp[i(θ₀−ν log ε)],       R=exp(−πν/2)∈(0,1).

Thus the unknown fixed-domain **actual full-line** Weyl function has an explicit oscillatory threshold:

    m(iε) = iκ(1+r_ε)/(1−r_ε)+o(1),
    Im m(iε) = κ (1−R²)/|1−r_ε|²+o(1).

This gives the genuinely positive separated extrema κ(1−R)/(1+R) and κ(1+R)/(1−R). They are unequal for every ν>0. Because the unchanged reference source k has <k,R_∞(iε)k>=<v,k>+m(iε)+o(1) with real first term, its ordinary bare Abel zero spectral response has no limit. The earlier linear central-mass upper bound makes all ordinary normalized sharp and Gaussian approximations bounded; neither can have a limit, since a sharp limit would imply the same Abel limit by positive tail summation, while a Gaussian limit implies a sharp limit by the same positive folded-measure tangent/Laplace-transform uniqueness argument used previously (and hence the Abel limit). This is genuine fixed-domain nonconvergence, not a statement about an energy-dependent choice of domain or an unrescaled auxiliary wave.

More explicitly in the fixed real rank-one family A_t, the exact resolvent identity of the phase theorem gives for any finite real t

    D^{A_t}_ε(k)
      = [κ t²/(π(t²+κ²))] (1−R²)/|1−((t+iκ)/(t−iκ))r_ε|²+o(1),
    D^{A_t}_ε(h)
      = [κ³/(π(t²+κ²))] (1−R²)/|1−((t+iκ)/(t−iκ))r_ε|²+o(1),

where D=(1/π)Im<probe,R_t(iε)probe>. These follow by the actual numerator formulas t² Im m/|t−m|² and κ² Im m/|t−m|²; the denominator is uniformly separated from zero here because R<1 is fixed. For k in its matched t=0 realization the response tends to zero; otherwise its liminf and limsup are distinct positive constants. For h the corresponding statement holds with the matched reference t=∞ and nonzero response for every finite t. No phase in this explicit family gives a nonzero convergent bare density for its unmatched quadrature. The exact uniform phase average of the two probes nevertheless converges to κ/π, and the [conditional phase law](lqc-zero-constraint-conditional-phase-selection.md) has Poisson center C_ε=r_ε+o(1), circling at fixed radius R. Therefore that positive near-zero experiment does not select one stable reflected phase in this genuine shallow sector.

The proof is for one specified (arbitrary j≥1) true dilation mode sector with its chosen full-line reference and finite-rank domain changes. It does not imply all extensions or all compact sources display oscillations, nor a unique alternative physical rigging. It is not valid by continuity at a=c (the expanding-cone rapidity interval then ceases to be finite) and does not address steep a>c. It resolves a concrete outstanding unaveraged threshold for actual shallow coupled preparations and explains why an exact positive phase-ensemble or a calibrated prescription can be necessary.

Lean 4.37.1 LQCExponentialShallowFixedDomainLogThreshold.lean checks the Milne principal/lower derivative algebra, true wall slope and displacement match, power-separated residual transfer, exact Weyl imaginary numerator and phase rotation extrema. Actual matched radial construction, original norm control, complex resolvent defect comparison and spectral consequences above are analytic.
