[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true fixed-domain negative tower spectral filter synthesizes the original matched scalar waveform

The [actual negative narrow spectral tower](lqc-shallow-actual-narrow-negative-spectral-tower.md) measures positive near-zero spectral mass in geometrically spaced increasingly small windows for the full original shallow negative-exponential LQC constraint 0<a<c. Here the tower is used for an additional **state** result, not just its weights: the positive Lorentzian spectral filter around its actual negative center, applied to the same fixed compact-clock source, tends in the original local K norm to the actual scalar zero wave of the corresponding matched domain. No Gram inversion, varying boundary domains, or independent-volume approximation is used. The extra analysis is one more genuine soft-wall correction and the first true energy-variation wave at zero, including its resonant logarithmic matching order.

Use the shallow mode notation F_+=U−iV, F_−=U+iV, with leading s^{± iν}sin(ν ξ), W(U,V)=κ>0, real cutoff w=ζ U, v=ζ V, k=C*v, and fixed A_∞ containing w. The original scalar-mode construction can from the outset be taken to sufficiently high finite asymptotic order here; the phase/tower results for these same true modes use only their nonzero leading normalization and previous controlled residuals. This proof does not assume uniqueness of a mode specified only by its leading past asymptotic. All its fixed sources and its fixed domain are taken from the thus constructed true modes.

Let r_l be the actual negative center sequence of the previous theorem and h_l=r_l^(1/40). Define, by ordinary positive functional calculus of this chosen actual A_∞,

    Y_l=(1/r_l) [(r_l h_l)² / ((A_∞+r_l)²+(r_l h_l)²)] k.

For every compact finite scalar gate I the result is

    1_I Y_l → −(2/ν) 1_I U       strongly in L²(I;K).

Moreover ||Y_l||²∼(2κ/ν)/r_l and ||A_∞Y_l||=O(√r_l). The normalized auxiliary vectors are therefore genuine normalizable approximate physical states, with normalized constraint residual O(r_l), and their actual conditional clock/volume probabilities tend in total variation to those of the matched generalized zero solution U. The unnormalized local waveform convergence above is needed to establish this: norm transfer from the shrinking spectral probability alone would not suffice.

## 1. Second exact soft-wall displacement for the nonreal radial trial

Retain the [exact Milne and optical-wall coordinates](lqc-shallow-fixed-domain-log-periodic-zero-spectrum.md): t=−T, y=x−ρT, σ=√(1−ρ²), wall coordinate Z=−y/σ+C₀+O(e^{2cy}); ν=jπ/atanhρ. Write r for the small energy scale, z=r(−1+ih), μ=√r and O(T,x)=K_{iν}(√(−z)s)sin(ν ξ) for the outer decaying solution. L(T)=∂_x O(T,ρT) is the same true free outer slope as before. Free equation and moving Dirichlet value give exactly at x=ρT

    O_T=−ρ L,     O_{xx}=−2ρ L'/σ²,     O_{Tx}=(1+ρ²)L'/σ².

Indeed differentiate O(T,ρT)=0 twice, use O_{TT}=O_{xx} there, and use L'=O_{Tx}+ρ O_{xx}. Every derivative of order p of the radial wave obeys O(T^−p) uniformly as z/r varies near −1 (bounded μT derivatives at zero and exponential decay for large μT).

Put δ=σ C₀/ρ. Improve the outer choice to the actual *free translated solution* O(T+δ,x), not just a fictitious shifted boundary condition, plus c₂ L'(T) γ(x/T), where γ is the fixed smooth profile with γ(0)=0, γ(ρ)=1. Its Taylor coefficients in y about the true leading wall, through second inverse-T order, are

    constant: −σ C₀ L−ρδ² L'/σ²+c₂ L',
    linear:   L+δ(1+ρ²)L'/σ²,
    quadratic: −ρ L'/σ².

The actual inner comparison is

    I(T,Z)=−σ L(T) Z + L'(T) B₂(Z),
    B₂''(Z)=−2ρσ γ_w(Z),    B₂(0)=0.

Here γ_w=1/√(A_wall−ρ²) is the true static wall drift factor, tending to 1/σ. This cancels the order T^−2 source left by the leading inner linear solution in the exact comparison equation U_ZZ=U_TT+2ργ_w U_TZ+zU. At large Z the second profile is −ρ Z²+bZ+c+exponential remainder. Its free linear slope sets

    b=2ρ C₀−δ(1+ρ²)/σ,

matching the outer coefficient of y. Then take c₂=−ρ C₀²+bC₀+c+ρδ²/σ² to match its constant. This is precisely a second-order match in the *original* soft-wall coordinate; all three Taylor coefficients agree. The profile B₂ remains smooth odd at Z=0 (its second derivative is odd), and the actual-angular boundary remains unchanged.

Splice on y∈[−2K log T,−K log T] as before. The difference of the two expansions is now O(T^−3 polylog T), including its required fixed scalar/spatial derivatives. The translated radial outer solves its free equation exactly, while its c₂ correction has residual O(T^−4) uniformly (including z term by the μT-weighted Bessel bound). The inner leading spectral term z I is O(T^−3 polylog) and all unremoved time derivatives are O(T^−3) or smaller; the residual decays as e^−cy at the true right angular wall. The wall coefficient difference remains exponentially small on the inner domain and polynomially negligible in the outer by choosing K. Hence by the same original Hilbert derivative bound as earlier,

    ||(C−z) u_app(−T)||_K ≤ C T^−3 (1+log T)^p.

This improves the genuine far-past Hilbert-source error to O(T_m^−5/2 log^p) beyond a clock match T_m. The estimate is uniform for z/r close to −1 in the upper half-plane.

## 2. The first true energy-variation wave, including its resonant log term

For either zero-wave sign with λ₀=±iν there exists an actual inhomogeneous wave F₁ satisfying C F₁=F₀ in the past, with F₀ the corresponding true zero mode, and free leading term

    F₁ ~ −s² F₀^leading/[4(1+λ₀)].

Its outer next order is at most O(T polylog T), with one fixed-clock derivative O(polylog T), and its inner leading size is O(T(1+Z)), with corresponding fixed-clock derivative O(T polylog T) over the logarithmic wall collar. In particular ||F₁||_K=O(T^{5/2} polylog T). We justify this by a finite all-order matching construction, not by differentiating an assumed analytic threshold wave.

In the free cone write A=T+x, B=T−x (here A,B are scalar null variables). The already established arbitrary finite massless outer expansion is Σ_h d_h(A^{λ₀−h}−B^{λ₀−h}). Since C_free=−4∂_A∂_B, its explicit forced particular solution is the finite sum

    − d_h AB (A^{λ₀−h}−B^{λ₀−h})/[4(λ₀−h+1)].

Every denominator is nonzero. Its leading term is the displayed s² correction; it vanishes at x=0. Add homogeneous free corrections at orders λ−h, λ=2+λ₀, of the form A^{λ−h} P_h(log A)−B^{λ−h} P_h(log B), with P_h a polynomial to be chosen. The inner corresponding ansatz is Σ_h T^{λ−h} C_h(Z,log T), polynomial in log T. In the exact comparison wall equation the source is the known massless inner expansion (at order h−2 because λ−λ₀=2); time derivatives generate only lower terms, with ∂log T of polynomial coefficients, exactly as in the shallow homogeneous construction. Thus C_h'' is an already known combination of lower profiles and of massless index h−2. Integrating twice with C_h(0,log T)=0 gives a free linear slope polynomial in log T and, as Z→∞, a polynomial in Z of degree at most h with log-polynomial coefficients, plus exponentially decaying polynomial tails. The same statement follows inductively after each derivative needed for the finite matching. On re-expressing this asymptotic in y, all coefficients of degree at least two agree with the free outer polynomial in y because both solve the same forced free equation to that order and lower orders have already matched.

The free inner slope polynomial fixes the remaining y-linear difference. For the constant difference the new homogeneous outer correction P_h acts by the polynomial map

    P(L) ↦ (1+ρ)^{λ−h} P(L+log(1+ρ))
              −(1−ρ)^{λ−h} P(L+log(1−ρ)),       L=log T.

For h≠2 the two prefactors differ in magnitude, so this map is triangular and invertible on each finite-degree polynomial space. At the **resonant h=2** the prefactors coincide because ν is the true cavity integer frequency. The map is then a translated finite difference in L with distinct shifts, taking degree m+1 polynomials onto degree m, up to its free constant. Its nonzero leading coefficient is the common nonzero prefactor times (m+1)[log(1+ρ)−log(1−ρ)]. Choosing the constant zero solves the missing matching coefficient by a logarithmic outer term. No resonant denominator is divided by zero. The homogeneous addition affects the boundary slope only at the following order, as before, so the recursion is well-defined. At h=0 the forced leading outer wall value is zero, so there is no additional free homogeneous leading term; the leading displayed s² source solution is retained.

Proceed to any required finite order H. The usual splice on y∈[-2√T,−√T] now has Taylor errors of order T^{2−(H+1)/2} times a fixed log polynomial and its differentiated versions; the true-vs-wall coefficients remain exponentially small. Choose H large enough. Choose the exact massless F₀ itself from its prior all-order construction to an order sufficiently higher that its difference from the massless comparison is arbitrarily small in the needed weak optical source and differentiated source norms (the previous differentiated-energy correction gives this with polynomial conversion loss). This makes the residual C F₁,app−F₀, and its co-moving derivative, O(T^−M) for any predetermined M. The same true polynomial forward propagation bound then constructs F₁ by evolving the inhomogeneous equation from the comparison data at far-past times and sending those times to −∞. The residual integral converges and the resulting original strict wave differs from the prescribed comparison by as many inverse powers as needed. This supplies the asserted genuine past variation wave and the claimed bounds from its actual leading outer/inner terms. The finite scalar evolution extends it at every finite clock. We may cut this *energy correction* off after any fixed finite scalar time; its extra residual then costs only O(z) on that fixed interval.

## 3. Improved close-negative-axis residual and true local vector comparison

Choose μ=√r and T_m=μ^−4/5 as before. For T≥2T_m use the just improved second-wall radial comparison; for T≤T_m take the actual zero combination α F₊+β F₋ plus z times its actual first variation α F₁,+ +β F₁,−, smoothly cutting the added z correction off at a fixed later finite time. The coefficients α,β are the small-argument Bessel coefficients with the unchanged sign branches. They are bounded uniformly for z/r near −1. Glue smoothly in T∈[T_m,2T_m].

For clarity, the relevant error budget before normalization is as follows.
* The far-past radial source residual is O(T_m^−5/2 log^p)=O(μ² log^p) by the second wall correction.
* Small-argument Bessel expansion through its first z term has remainder O(μ⁴T⁴) and its first derivatives O(μ⁴T³), uniformly in the broad cavity. The retained z term is precisely the leading forced F₁ outer term. The difference of F₀ and the improved zero-energy comparison in the bulk is O(T^−2) with derivative O(T^−3): the free translation δ gives exactly the known d₁ shift of the original homogeneous asymptotic, and the retained displacement starts at second order. The F₁ variation difference is O(T polylog) with derivative O(polylog), so after multiplying by z it contributes O(μ²T polylog) and derivative O(μ² polylog). Width O(T), the true Hilbert norm/derivative bridge and cutoff derivatives T_m^−1,T_m^−2 consequently yield broad-region splice residual O(T_m^−3+μ²+μ⁴T_m³) times polylog.
* In the thin inner/logarithmic collar the true massless first wall coefficient is the same as that of the trial. Its remaining difference with the improved radial comparison, after the small-argument expansion, is bounded by O(T^−2 polylog+μ²T polylog+μ⁴T³ polylog) including a fixed-clock derivative; the possibly larger fixed-clock F₁ derivative here is explicitly retained. Over the collar width O(log T), plus its exponentially decaying strong-wall tail, the splice cost is consequently bounded by O(T_m^−5/2+μ² T_m^(1/2)+μ⁴ T_m^(5/2)) times polylog. Earlier high-order exact matching errors can be made arbitrarily smaller in the original K norm.
* On the unsuppressed actual region T≤T_m, C(F₀+z F₁)=zF₀, so the new residual is −z²F₁. Its norm on the past interval is O(μ⁴T_m³ polylog) since ||F₁||_K=O(T^{5/2} polylog). The fixed later-time variation cutoff and the true massless normalizable right tail cost O(r).

These bounds give an unnormalized full-line actual source residual O(r^{4/5}(1+|log r|)^p), strictly better than the previous O(r^{3/5}) bound. The exact first variation and the second wall term are both necessary for this estimate; we have not merely differentiated the earlier o(√r) asymptotic. For the geometric centers r_l take h=r_l^(1/40). The coefficient of V in the right tail has modulus comparable to h, as in the negative-tower theorem. Normalize by that coefficient. Then ψ_l has true right tail V+λ_h U, with h λ_h→2i/ν and the genuine fixed local z-variation vanishing when multiplied by h. Its full residual e_l obeys

    ||e_l||_H ≤ C r_l^{4/5} h^−1 (1+|log r_l|)^p.

The past comparison decays at each r>0; the future energy variation cutoff has been removed at fixed finite time. Hence ψ_l−v−λ_h w belongs to the true common minimum graph by the same bounded-cut and decaying-past graph argument. The original defect is exactly g_z=ψ_l−R_∞(z)e_l.

We now need genuine **local vector norms**, not only the particular Weyl leg bound. The existing universal [compact-clock symmetric window estimate](lqc-two-sided-threshold-and-fractional-rigging.md) gives μ_F([-s,s])≤C_I√s||F||² for every F supported in a specified finite I and any self-adjoint realization. Comparing the resolvent kernel with its central mass and doubled annuli as in the negative-tower proof now yields

    ||1_I R_∞(z)|| = ||R_∞(conj z)1_I|| ≤ C_I r^−3/4 h^−1.

Since h=r^(1/40),

    h||1_I(g_z−ψ_l)|| ≤ C_I r^(1/20)h^−1 (1+|log r|)^p →0.

For any fixed I, the exact local normalized trial equals h times the true zero combination plus its bounded-region energy variation, so h1_Iψ_l→(2i/ν)1_I U. Finally g_z=v−R_∞(z)(k−zv). Its term h z R_∞(z)v tends to zero in local norm by the same estimate (O_I(r^1/4)||v||). Thus h1_I R_∞(z)k→−(2i/ν)1_I U strongly. Reality and the adjoint resolvent relation give the corresponding conjugate limit at conj z. The positive operator h Im R_∞(z) applied to k is exactly Y_l in the statement, proving its strong original local waveform limit with the explicit real amplitude.

## 4. Actual normalized approximate physical states and conditional readouts

Write f_l(E)=(r_l h_l)²/[(E+r_l)²+(r_l h_l)²], so Y_l=r_l⁻¹ f_l(A_∞)k. Its norm is obtained directly from the true [negative narrow-tower mass](lqc-shallow-actual-narrow-negative-spectral-tower.md). On the measured width r_l^(1+1/20) the multiplier f_l tends uniformly to one since that is narrower than r_l h_l. Hence ∫ f_l² dμ_k≥(2κ/ν)r_l(1−o(1)). Conversely f_l²≤f_l, and the exact Poisson readout gives ∫ f_l dμ_k∼(2κ/ν)r_l. This proves ||Y_l||²∼(2κ/ν)/r_l.

The constraint residual obeys ||A_∞Y_l||²=O(r_l). On |E|≤3r_l use E²≤9r_l² and ∫ f_l²=O(r_l); outside, E² f_l²≤C r_l^4 h_l^4/E² and the true linear central mass bound and doubled annuli yield ∫_{|E|>3r_l} E^-2 dμ_k=O(1/r_l). Dividing by r_l² gives the stated bound. Thus each normalized vector is a true near-zero approximate physical state of the fixed original domain, regardless of whether finite negative peaks are point or continuous spectrum.

For a nonempty finite scalar gate I, the limiting true wave U is nonzero on I by original Cauchy uniqueness. Local strong original Hilbert norm convergence entails L¹ convergence of the squared amplitudes in scalar time × actual countable volume (by Cauchy–Schwarz applied to the difference of squares). Therefore after dividing by their nonzero gate integrals the actual conditional probabilities converge in total variation, simultaneously for all Borel scalar subwindows and all physical volume subsets in I. The auxiliary normalization of Y_l cancels in these conditioned measurements. Thus the actual fixed-domain negative spectral tower prepares the genuine scalar-time matched wave, not merely a formal asymptotic spectral label. Finite collections of these true modes may be combined coherently in the same fixed reference domain (using their respective tower center sequences and fixed coefficients; local convergence is linear). No claim of a complete wave synthesis for every possible rough zero state or of an ordinary unsmoothed scalar normalization is made.

Lean 4.37.1 LQCExponentialShallowFixedDomainWaveSynthesis.lean checks the moving Dirichlet second derivative coefficients, exact second displacement polynomial, resonant logarithmic matching base, local resolvent power budget and positive spectral multiplier norm bound. The first true energy variation, corrected nonreal past matching and full local waveform convergence are analytic.
