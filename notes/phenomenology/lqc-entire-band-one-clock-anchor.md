[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# One finite scalar window is spectrally complete for the whole physical threshold band

This sharpens the [finite-source inverse-square criterion](lqc-whole-compact-source-spectral-matching.md) for the original coupled, infinite-volume-lattice LQC scalar constraint. Fix the regular full-line reflection family A=A_U described there. The result is exact near zero, for any positive slope of the exponential, without assuming that the actual spectral measure is absolutely continuous or that boundary conditions exhaust the singular global domain. We reduce the whole small-energy band, not just an escaping-wave subspace, to a single volume-valued positive measure on a freely chosen finite scalar observation window. We do **not** claim to have evaluated this remaining measure.

## Explicit analytic coordinates in any finite-duration source

Use D=dN, the full two-sign homogeneous wave map P_T:K⊕K→H_T, and the causal whole-line inverse R_T for sources supported after the finite scalar cut, as in the [Volterra moment proof](lqc-whole-causal-threshold-moment-hierarchy.md). Let L_U=D^{1/2} U D^{−1/2}, bounded and invertible on K by the assumed graph-scale regularity. For a source F supported after the cut define the entire K-valued mismatch

    p(z;F)=P_T*(I−zR_T)⁻¹F,          b(z;F)=p₋(z;F)+L_U p₊(z;F).

The series is entire by the true clock-ordered factorial estimate. The retarded wave R_T(z)F=R_T(I−zR_T)⁻¹F satisfies (C*−z)R_T(z)F=F. As an element of the zero-energy maximal graph its complete forcing is (I−zR_T)⁻¹F, so the previous exact current law gives its strict zero-energy asymptotic trace and shows that it belongs to Dom A precisely when b(z;F)=0, including nonreal z. These formulas do not solve a complex-energy eigenproblem by declaring a real Hamiltonian complex: they are the analytic resolvents of a true *causal* Volterra equation and a fixed linear self-adjoint domain. Moving the earlier clock cut to the left does not change the trace or mismatch, since the retarded wave is identically zero before the source. Equivalently p(z;F) is obtained by testing F against the fixed-right-trace homogeneous solutions at conjugate spectral parameter on its support.

Fix one bounded nonempty scalar window J once and for all. Choose a bounded preparation map L:K→H_J with b(0;Lξ)=ξ, e.g. use the finite-window optimal dual control to realize p₊=0,p₋=ξ. Define

    J(z)ξ=b(z;Lξ),          B_F(z)=J(z)⁻¹ b(z;F).

J(0)=I, so J(z)⁻¹ is analytic on some fixed |z|<ρ₀. The same ρ₀ works for every bounded source interval (and for any individual H_T), irrespective of how early or late it is. B_{Lξ}(z)=ξ identically, not just at zero. With T now before both supports, the actual strict retarded solution

    v_F(z)=R_T(z)[F−L B_F(z)]

has exactly zero mismatch. It belongs to Dom A, depends analytically on z in its graph norm, and obeys F=L B_F(z)+(A−z)v_F(z). The graph norm analyticity follows from analyticity in H and Av_F(z)=F−LB_F(z)+zv_F(z). This eliminates the source discrepancy with a *genuine domain element*, not an uncontrolled high-energy error.

## Exact projection formula, positive matrix measure and cyclicity

Write B_F(z)=Σ b_{F,k} z^k and v_F(z)=Σ v_k z^k. Coefficient comparison yields F=L b_{F,0}+A v₀, v_{k−1}=L b_{F,k}+A v_k for k≥1. For any Borel set S⊂[−r,r] with r<ρ₀, E_S=1_S(A), this gives exactly

    E_S F = Σ_{k=0}^∞ A^k E_S L b_{F,k}.

Indeed the remainder after k=m is A^{m+1}E_S v_m, bounded by r^{m+1}∥v_m∥. Analyticity on r<ρ<ρ₀ gives ∥v_m∥≤C_{F,ρ}ρ^(−m). Because A is bounded on the band, no unproved product of unbounded operators occurs here. The statement remains valid if S is noninterval or supports singular spectrum.

Put Σ_U(S)=L*E_S L; it is a positive operator-valued measure obtained by actual spectral observations on **one** clock window. For all finite-time sources F,G the complete original near-zero spectral measure is

    <F,E_S G> =
       Σ_{k,l≥0} < b_{F,k}, [∫_S E^{k+l}dΣ_U(E)] b_{G,l} >.

The series is absolutely norm-controlled by two geometric sums, so this expression needs neither an operator-norm density nor a vector-valued Stieltjes regularity assumption. In integral notation it is the sesquilinear pairing of B_F(E), B_G(E) against Σ_U(E). Projected compact-clock auxiliary sources are dense in ran E_[−r,r], because the sources themselves are dense in the whole original auxiliary space. The projection formula therefore proves that the span of E_[−r,r] Lξ and its powers of A is dense in the **entire** global spectral band. In other words this single K-valued family is cyclic for the small band, even if the self-adjoint completion has poorly understood other Cauchy sectors. There is no missing additional sector within this statement hidden from the chosen anchor probes. For nonzero ξ, Σ_U([−r,r]) has strictly positive quadratic form on ξ by the causal support theorem. Moreover the inverse-square moment of every such anchor preparation diverges since b(0;Lξ)=ξ. Neither statement fixes its density.

## Positive rigging: an exact criterion rather than an assumed limit

Let Q_r(F,G)=<F,E_[−r,r]G>/(2r). All finite-clock F satisfy

    Q_r(F,G)−Q_r(L B_F(0),L B_G(0)) → 0.

A useful direct proof that does **not** assume the two individual terms stay bounded: the source F−LB_F(0) is A v_F(0), so its projected norm is at most r∥E_[−r,r]v_F(0)∥=o(r) since A has no zero atom. Expand both slots and use that all projected norms of fixed vectors are bounded. For the Abel kernel and the Gaussian kernel the same conclusion follows because the multipliers εE/(E²+ε²) and (E/ε)exp(−E²/ε²) are uniformly bounded and tend strongly to zero. More generally this works for regularly scaled kernels ε⁻¹m(E/ε) with xm(x) bounded and tending to zero at infinity. Thus strictly matching any source discrepancy removes *both* diagonal and mixed zero-readout differences, without picking a regularity exponent for the unmatched spectral amplitude.

In particular a common finite sharp-window rigging exists on **all** compact-clock sources iff Σ_U([−r,r])/(2r) has a finite weak operator limit H_U. The forward implication tests the anchor family and applies uniform boundedness; the reverse implication follows by the previous difference estimate. In that case the form is <B_F(0),H_U B_G(0)> and its physical completion is the closure of ran H_U^{1/2} inside K; B_{Lξ}(0)=ξ gives surjectivity of preparations. If the limit is only subsequential or exists only on a proper test class, do not call this the full physical Hilbert space. The genuine remaining scalar-rigging problem is now the zero-energy behaviour of the single positive anchor measure; we did not replace it by an arbitrary spectral ansatz.

Lean 4.37.1 target `LQCExponentialAnchorSpectralReduction.lean` checks exact projected Taylor telescoping for arbitrary additive operators, normalization of the analytic anchor chart, two-source cancellation, and the paired spectral power. Hilbert-space convergence, whole-line domain control, cyclicity and weak limit arguments are analytic.
