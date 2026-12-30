[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive log-clock scattering Hilbert space and a relational volume PVM for a genuine shallow LQC sector

The [shallow global modes](lqc-negative-exponential-shallow-global-dilation-modes.md) have a physically meaningful positive incoming-frequency split and can also be paired into real standing solutions of one actual self-adjoint constraint. Here we construct that sector Hilbert space, show how common compact scalar-slab sources distinguish its basis states, and define a **positive probability readout for coherent superpositions**, not just the signed current of a single mode. It is a choice of incoming-flux normalization on this sector, not an identification with an as yet unknown complete Abel/Dirac rigging. All geometrical volume samples below use the original integer n=|ν|/(4λ).

## Standing solutions and a positive, independently normalized physical sector

Let 0<ρ=a/c<1, η=atanh ρ, μ_j=πj/η, and let f_j be the complex true zero wave of the earlier construction, with leading T^(iμ_j)[(1+r)^(iμ_j)−(1−r)^(iμ_j)], T=−φ. Its conserved Klein–Gordon pairing, conjugate-linear in the first argument, is (i/2)[(f,g')_K−(f',g)_K]. The exact bulk normalization already established gives unit positive-frequency modes

    u_j=π f_j/√(8c μ_j η),        (u_j,u_k)_KG=δ_jk,
    (conjugate(u_j),conjugate(u_k))_KG=−δ_jk,
    (u_j,conjugate(u_k))_KG=0.

For the cross form at equal index the bilinear antisymmetric Wronskian of a mode with itself vanishes; different frequencies' cross forms vanish by the constant-current/log-oscillation argument. On their finite positive span H_log u_j=μ_j u_j is diagonal and positive. Its self-adjoint realization in the incoming KG completion has domain Σ μ_j²|a_j|²<∞, with unitary exp(i s H_log) for log-clock translations.

To impose a genuine right-end domain take the real f-domain containing all cutoffs of s_j=u_j+conjugate(u_j), constructed on the full coupled constraint. In the finite span of the constructed positive and negative waves a standing solution satisfies the right domain condition **if and only if** its negative coefficients equal its positive coefficients: pairing the cutoff against every s_j tests the differences separately, and the converse is immediate. This statement makes no claim about sectors not in that span. The map s=Σ a_j s_j ↦ s_in=Σ a_j u_j is injective, and transporting the actual positive incoming KG pairing gives

    (s,t)_phys,in=Σ conjugate(a_j)b_j.

Its completion is ℓ². The total signed KG norm of a standing wave vanishes; it must **not** be used in place of this nonzero incoming-flux norm. This choice is physically anchored to the asymptotic clock split rather than inferred solely from linear independence.

Each finite standing solution really solves the chosen self-adjoint constraint weakly on a dense class of right-domain tests. If ψ∈Dom A_s has support bounded to the left in scalar time, then so does A_sψ by locality. Cut s_j to the right of a still earlier fixed slab; that cutoff belongs to Dom A_s. It equals s_j on the support of both tests and its operator image is supported entirely to their left. Hence (s_j,A_sψ)=0, with an honest integral finite since s_j is auxiliary L² on every right half-line. This class includes the original compact-scalar, finite-volume core. Further, pick the normalized real complementary waves v_j so W(s_j,v_k)=δ_jk and set k_j=S*(ζv_j). By the cutoff Green identity, (s_i,k_j)_slab=−δ_ij. Thus a finite physical coefficient vector can actually be reconstructed from compact-scalar-slab probes. The Hilbert completion refers to the incoming scattering data; convergence of arbitrary ℓ² superpositions as pointwise waves at every finite clock is not assumed.

## Relational volume on an intrinsic past time, including interference

Define x_n=log n/c and an intrinsic clock τ via T_n(τ)=√(τ²+x_n²) at volume n. Its associated rapidity s_n=arsinh(x_n/τ) obeys dx_n=T_n ds_n, r_n=tanh s_n, and T_n±x_n=τ exp(±s_n). Thus the natural logarithmic-lattice weight on 0≤s_n≤η is 1/(c n T_n), whose sums are Riemann sums for ds. All samples with s_n in that interval use scalar times −τ cosh η≤φ≤−τ. This adaptive clock is a defined asymptotic relational readout, not a claim about a preferred proper time in full LQG.

For a finite standing preparation s=Σ a_j s_j compute the incoming frequency-normalized field Z=√(c H_log) s_in. The square-root frequency factor is essential: raw scalar position amplitudes have an extra 1/√μ_j from KG normalization. Define the positive measurement on actual integer volumes for a rapidity interval B⊂[0,η]:

    Q_τ(B;s)= Σ_{s_n∈B} |Z_n(−T_n(τ))|² /(c n T_n(τ)).

The original inverse-sine asymptotics give, in every compact bulk interval and for each mode, leading samples

    √(c μ_j) u_{j,n}(−T_n) =
      i√(2/η) exp(i μ_j log τ) sin(μ_j s_n) + small.

This extends the [equal-scalar volume estimate](lqc-shallow-dilation-physical-volume-law.md); taking n-dependent times deserves a check. For exact-minus-approximate errors e_j of arbitrarily chosen O(T^−3) with scalar derivative in K, Minkowski and the fundamental theorem at each volume give

    ||(e_{j,n}(−T_n))_{s_n≤η}||_K ≤ ||e_j(−τ)||_K
         +∫_τ^(τ cosh η)||e'_j(−u)||_K du = O(τ^−2).

Thus the adaptive sampling has not silently exchanged a different time limit in every volume component. Approximate bulk fields have uniform O(1/τ) coefficient errors as before. Globally their inverse-sine coefficients stay bounded, so the omitted boundary rapidity strips cost O(length) in the weighted sum; the n=1 endpoint has weight O(1/τ). The integrands are finite-mode trigonometric polynomials with uniformly bounded first derivatives. The resulting asymptotics, including cross-mode phases, are

    Q_τ(B;s) = ∫_B | √(2/η) Σ a_j exp(iμ_j log τ) sin(μ_j s') |² ds' + o(1).    (1)

In particular Q_τ([0,η];s)→Σ|a_j|², not merely a normalization adjusted separately for each time. Let W map the jth unit incoming coefficient to √(2/η)sin(μ_j s) in L²((0,η),ds). The complete Dirichlet sine basis makes W unitary onto that interval space. The limiting phase-resolved observable

    P(B;v)=exp(−i v H_log) W* 1_B W exp(i v H_log)

is therefore a genuine orthogonal projection-valued measure (PVM) on the sector ℓ². For finite preparations its expectations are limits of the positive, true-volume readouts along log τ=v+2η k →∞. Continuity extends these expectations to the completed coefficient space; we do not interchange an uncontrolled infinite-mode sum with the actual finite-clock limit. At fixed scalar time the signed local KG current need not be nonnegative for arbitrary superpositions; (1) is a different, explicitly positive incoming measurement.

Since μ_j=π j/η, **all finite coherent incoming packets recur** on this intrinsic log clock: a shift of 2η restores (1); a shift of η reflects its probability profile s↦η−s because (−1)^j sin(μ_j s)=−sin(μ_j(η−s)). Thus for the source's λ_s=1 the recurrence multiplies τ by (√6+1)/(√6−1)=(7+2√6)/5. This is asymptotic recurrence of the normalized incoming profile in specified relational coordinates, not a periodic universe in scalar or spacetime proper time.

Model sources: [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893); [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190). The Lean leaf `LQG.Phenomenology.LQCExponentialPositiveLogClock` checks characteristic-time invariants, true logarithmic-lattice Jacobian, the frequency-normalization cancellation and recurrence factor. The unitary sector, dense-domain and actual sampling limits are analytic.
