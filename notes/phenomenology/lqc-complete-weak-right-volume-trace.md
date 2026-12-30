[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete right-end trace for all weak scalar zero solutions, and the actual volume density operator

The original negative exponential coupled LQC constraint of [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) has already been shown to have [complete right-end traces for strict finite energy](lqc-full-exponential-right-endpoint-scattering.md). Here that hypothesis is removed at the right scalar endpoint. Every locally auxiliary-square-integrable distributional homogeneous solution there has a unique pair of normalizable volume trace profiles, even when its classical energy or its boundary flux diverges. There is also a positive trace-norm scalar-tail measurement that reads those profiles directly. No assertion of global auxiliary zero eigenvectors is made: the [scalar past theorem](lqc-negative-exponential-no-zero-point-spectrum.md) still excludes them.

## 1. True weak wave operators and which regularity flux requires

Set τ=exp(aφ), Ψ=τ^(-1/2)u(τ), d=√q/a, K=ℓ²(1/n), N e_n=n e_n for orthonormal original volume vectors. At the actual physical zero,

    u''+[D²+τ^-2 B]u=0,   D=dN,   B=Θ/a²+1/4.

Write K_s=Dom N^s/completion for all real s, and X_s=K_s⊕K_(s−1) as a Cauchy phase space. For finite complex volume fields vanishing at the original ghost zero and outside their support, the precise source form satisfies

    4 Σ_{n≥1} n |u_n|² − Σ_{n≥0}(n+1/2)|u_{n+1}−u_n|²
                        = Σ_{n≥0}(n+1/2)|u_{n+1}+u_n|².

This is a literal positive complement on the finite-volume core, with the original initial link. It proves 0≤B≤(4c²/a²+1/4)N² by density. Put H_τ=D²+τ^-2 B and R_τ=H_τ^-1:K_-1→K_1. On τ≥τ₀>0, H_τ is uniformly form-equivalent to N², so J=∥u∥²+〈u',R_τ u'〉 is equivalent to the squared *weak* X₀ norm. Direct differentiation on the dense smooth core gives

    J'=−〈R_τ u', H_τ' R_τ u'〉=2τ^-3〈R_τ u', B R_τ u'〉,
    0≤J'≤C τ^-3 J.

Thus the evolution is uniformly bounded in both directions on X₀ along this whole endpoint, just as it was on X₁. Every locally square-integrable K-valued distribution solution comes from this extension: on compact τ intervals u''∈L²_loc K_-2 by the literal finite-band n² coefficients, so the cutoff-integration argument componentwise yields u'∈L²_loc K_-1. At almost every interior point it has X₀ data. Uniqueness relative to the extended propagator follows by dual testing against the smooth backward inhomogeneous adjoint with terminal zero data, exactly as in [the weak past proof](lqc-negative-exponential-no-zero-point-spectrum.md). No regularity at infinite τ or in n is assumed in that step.

The genuine two-sided wave operators and inverse known on X₁ extend to strong two-sided limits on X₀: they converge on dense smooth data, the free D oscillator group is uniformly bounded on X₀, and the full forward/backward factors are uniformly bounded there by J. Their limits are mutual inverses by strong product convergence under uniform boundedness. Interpolating the weighted Hilbert scales, or bounding on smooth dense vectors in each interpolated space, gives the same complete assertion on every X_s, 0≤s≤1. Specifically there are unique h_+,h_-∈K_s with

    u(τ)=exp(iDτ)h_++exp(−iDτ)h_-+o(K_s),
    u'(τ)=iD[exp(iDτ)h_+−exp(−iDτ)h_-]+o(K_(s−1)).

Every such pair is realized by true homogeneous right-end Cauchy data; the data and traces map boundedly and bijectively. For example the two unmodulated traces are directly recovered by exp(∓iDτ)[u ±(iD)^(-1)u']/2 in K_s. In particular auxiliary square-integrability towards the right follows for every X₀ solution after restoring the measure dτ/(aτ²). Conversely local auxiliary-square-integrability already gave X₀ data.

There is a real boundary distinction between existence of these normalizable traces and continuity of the full Wronskian. The original flux pairing 2ia[〈D^(1/2)h_+,D^(1/2)g_+〉−〈D^(1/2)h_-,D^(1/2)g_-〉] is continuous on X_(1/2), by the trace result and duality, and still agrees there with the clock Wronskian by approximation. This index is sharp for a continuous form on the *whole* X_s: a single-sign high-volume profile h=n^-s e_n has fixed K_s norm but flux magnitude 2ad n^(1−2s). For s<1/2 it diverges. General rough X₀ right solutions are not automatically scalar-cutoff graph-domain preparations; cutting them introduces their possibly K_-1-only derivative. This is not a boundary triple for the full maximal graph domain.

## 2. A positive trace-norm volume measurement, even with divergent first moment

For a genuine solution define, in the original auxiliary K,

    R_T=aT∫_{(log T)/a}^∞ |Ψ(φ)〉〈Ψ(φ)|dφ
       =T∫_T^∞ |u(τ)〉〈u(τ)| dτ/τ².

For any of the weak traces above this is positive trace class and has the actual trace-norm limit

    R_T → Σ_{n≥1} (|〈e_n,h_+〉|²+|〈e_n,h_-〉|²)|e_n〉〈e_n|.

Proof: replacing u by its exact free trace costs at most sup_{τ≥T}∥u−u_free∥(sup∥u∥+sup∥u_free∥), using the trace norm of a rank-one operator and total clock-tail weight one. The free pure density is a continuous trace-class valued periodic function of period P=2π/d: the true integer volume frequencies are ±dn. Its period mean equals the displayed diagonal operator, first for any finite projection and then in trace norm by approximating the two K vectors. Even the +/− modes of the same positive n have distinct frequencies, so there is no hidden same-volume coherence in the mean. Subtracting the mean leaves a periodic trace-class integrand with a bounded primitive (norm at most 2P sup∥u_free∥²). Integration by parts against T/τ² gives O(P sup∥u_free∥²/T). This argument controls **all bounded volume-space observables at once**. It is not a claim of instantaneous decoherence or averaging over realizations of the constraint.

There is an optional controlled convergence rate. On X₁ data the tail Duhamel error in X₀ is O(T^-1∥data∥_{X₁}), since ∥B u∥_{K_-1}≤C∥u∥_{K₁} and τ^-2 is integrable. For the same error viewed as a map X₀→X₀ one has a uniform O(1) bound, so interpolation gives O(T^-s∥data∥_{X_s}) for 0<s≤1. This yields O(T^-s) convergence of the density for a fixed X_s state. Strong convergence for s=0 need not have a common rate. In particular the limit of aT times the scalar-tail auxiliary mass is ∥h_+∥²+∥h_-∥², strictly positive on every nonzero weak solution. After that normalization every probability sequence over true volumes is realizable *as this right-scalar-tail conditional measurement*, including infinite-mean distributions by using one normalizable sign profile. This does not assert arbitrary rough traces obey one chosen global self-adjoint boundary condition, nor identify this positive number norm with the Wronskian flux.

The dephasing is an operational choice: retaining an extra factor exp(−idkτ) in the same clock integral selects the kth Fourier harmonic of the free trace density, by the same periodic-primitive proof. A same-sign pair (i,j) lies at k=±(i−j) and opposite signs at k=±(i+j); for i≠j all four signs occupy different harmonics. Interference remains measurable when phase is retained. The positive unmodulated R_T alone retains just the intensities; higher harmonic insertions are not positive effects by themselves.

Targeted Lean 4.37.1: `LQCExponentialWeakRightTrace.lean` checks the finite complex original-lattice exact form complement with both endpoints, and `LQCExponentialEndpointDensityReadout.lean` checks signed positive-volume frequencies, exact character cancellation, sign extraction and weak trace quadratures. Banach/Hilbert evolution, functional-analytic interpolation, periodic trace-class integration and the extension-domain limitation above are analytical results.
