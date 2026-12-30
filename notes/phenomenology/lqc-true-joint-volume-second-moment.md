[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True second moment of the late-clock moving volume, not only a variance of a limit law

Consider the same original negative-exponential constraint and normalizable narrow positive-band packet prepared with a single incoming volume j and an outgoing phase at the same j, as in the [Bessel crossover](lqc-joint-late-clock-volume-bessel-ladder.md) and [ultra-high-volume limit](lqc-ultra-volume-clock-arcsine.md). The following argument closes the unbounded-observable gap in those statements. Let R>1, τ∈[T,RT], T→∞, Δ=j/T², and assume j/T→∞. For the conditional *actual normalized* geometric volume counts on this window,

    E[N−j]/Δ → 0,
    E[(N−j)²]/Δ² → β² K_R/2,     Var(N)/Δ² → β² K_R/2,
    K_R=(1−R⁻⁵)/[5(1−R⁻¹)],      β=c²/q.

This includes j/T²→s>0 finite and j/T²→∞, with no restriction on how fast j grows. In those regimes, respectively, the centered probability converges to the previous Bessel mixture in Wasserstein-2 (integer offsets) and the scaled probability converges to the previous mixed arcsine law in Wasserstein-2 (real offsets divided by Δ). The displayed particular moment limits apply also when T≪j≪T², but then the scaled measure need not converge in Wasserstein-2 to the point mass suggested by weak convergence: rare one-level transitions can matter to the scaled variance.

## An amplitude transport needed specifically for the unbounded volume observable

On the odd circle, P=∂τ²−(v∂b)² and (P+m_E/τ²)χ=0, with the [exact original speed and physical Fourier weights](lqc-exact-instantaneous-spectrum.md). Keep the *exact* periodic eikonal lifts Q_σ from the crossover proof, Q_τ=σvQ_b. For each σ choose the terminal-normalized real amplitude A satisfying

    (∂τ−σv∂b) A = − (v_τ/(2v)) A,         A(+∞)=1.

Along the actual flow this is a scalar exponential of an integrable coefficient. Since v−d=O_Cᵏ(τ⁻²), v_τ=O_Cᵏ(τ⁻³), and the characteristic maps and inverses have uniformly bounded spatial derivatives, A=1+O_Cᵏ(τ⁻²) for any fixed k. A_−(τ,b)=A_+(τ,−b). A summand A exp(ijQ)/√j now has **no order-j residual**. Indeed P Q=σv_τ Q_b, and the product-rule coefficient is σQ_b [2v(∂τ−σv∂b)A+v_τ A]=0. The remaining scalar multiplier r=P A+m_E τ⁻²A satisfies r=O_Cᵏ,E₀(τ⁻²). To see this without differentiating an unspecified big-O in time, write P A=(∂τ+σv∂b)(∂τ−σv∂b)A+σv_τ A_b and differentiate its explicit right side. Bounds hold uniformly for 0≤E≤E₀.

Odd-combine at the correct physical endpoints, [A_σ(b)e^{ijQ_σ(b)}−A_{−σ}(b)e^{-ijQ_{−σ}(b)}]/(2i√j). For every fixed j this has exactly the requested free scattering trace. The residual in H^(1/2) is at most Cτ⁻² uniformly in j by interpolation/multiplication and bounded composition by the actual bi-Lipschitz Q. In H^(−1/2) it is at most Cτ⁻²/j: for an unnormalized chiral factor, integrate e^{ijQ}=(ijQ_b)⁻¹∂b e^{ijQ} by parts against H¹, then interpolate the resulting H⁻¹ bound Cτ⁻²/j with the L² bound Cτ⁻² and divide by √j. The [strict and weak bounded two-sided propagators](lqc-complete-weak-right-volume-trace.md) for the original lattice, used in the zero-trace backward forced integral, therefore give

    ||u−u_WKB||_K ≤ C/(jτ),        ||N(u−u_WKB)||_K ≤ C/τ,
    ||(N−j)(u−u_WKB)||_K ≤ C/τ.

Here K is the actual volume space, not the Lebesgue angular norm. The same constants work for each bounded-energy right wave, hence also its true [normalizable band synthesis](lqc-actual-on-shell-clock-packet-synthesis.md), and for both trace signs. An O(1/τ) K bound alone would not have controlled the moment.

## Recovering the centered observable in the original volume basis

For F=Ae^{ijQ} before the √j normalization put L=−i∂b−j. Uniformly at τ=Tu and 1≤u≤R,

    L F=e^{ijQ}[Z A−i A_b],          Z=j(Q_b−1),
    (Z A−i A_b)/Δ = β u⁻² cos b + O(T⁻¹+j⁻¹),
    ||L² F||₂ ≤ C(Δ²+Δ+T⁻²).

The second line uses the Cᵏ derivative of the eikonal expansion; no expansion of a possibly enormous common phase jQ is needed. For the last estimate use L²F=e^{ijQ}[(Z²−iZ_b)A−2iZ A_b−A_bb]. Thus the unweighted first centered moment of each chiral ray, divided by Δ, tends to zero by the circle integral of cos b. Its second divided by Δ² tends to β²/(2u⁴). These statements are uniform in u.

This Fourier computation actually measures |k−j| in the two-sided angular transform. In the physical sine coefficients k≥1 there is instead a factor √(k/j) and a mirrored negative index. For k≥0 use |√(k/j)−1|≤|k−j|/j. For k=−m<0 one has (m−j)²(m/j)≤(m+j)⁴/j² and (m+j)²≤(m+j)⁴/j². Thus replacing the true positive sine coefficient (including its negative-frequency alias) by the ordinary full Fourier sequence costs at most C||L²F||₂/j in the first centered derivative norm; matching the unweighted vectors costs O((Δ+T⁻²)/j). The negative mirror has exactly the corresponding positive chiral amplitude by parity. The former error is o(Δ), uniformly, since Δ/j=T⁻²; the genuine forced error C/T is o(Δ) by j/T→∞. These are estimates of vectors, so they also transfer cross terms in expectations.

For the two opposite temporal traces, the interference phase is j(Q_+−Q_−). Its τ derivative has modulus ≥jd and second derivative is O(j/T²) on the window. The normalized prefactors from L F/Δ and A, together with their first τ derivatives, are bounded uniformly: differentiate Q_b via σ(v_b Q_b+vQ_bb)=O(T⁻²), and use the smooth transport for A. One integration by parts with the original normalized clock weight Tτ⁻²/(1−1/R) therefore kills all mixed-sign mass, first and second moment terms by O_R(1/j). The self terms give the stated constants since the clock variable X=T/τ is uniformly weighted on [1/R,1]. The use of positive-band synthesis is uniform for bounded sufficiently narrow ε, including shrinking ε; no order-one lower bound is claimed on the postselection probability. This computes an actual volume variance on normalized constrained preparations, not the unconditional universe's volume or a bare uncalibrated threshold spectral density.

The Lean 4.37.1 leaf LQCExponentialUniformVolumeMomentTransport.lean tests the principal/subprincipal cancellation, factored operator, original negative-frequency fourth-moment control, centering and clock weight identities. Characteristics, Sobolev propagation, normalization and convergence of the full infinite operator are mathematical arguments here, not Lean certificates.
