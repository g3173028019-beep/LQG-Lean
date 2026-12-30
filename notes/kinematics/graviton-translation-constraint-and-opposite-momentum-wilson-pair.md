[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine SU(2) Wilson probes after the torus translation constraint

The TT Fock graph calculations attached an embedded graph to a fixed origin. Here we impose the **actual total spatial momentum zero** constraint of the free two-helicity field on the flat cubic three-torus (period L, the previous convention L=2π). Compact translations are among the background Killing symmetries involved in the second-order constraints of compact GR, not an internal SU(2) rotation of an edge. They are only a *part* of the nonlinear constraints: see the separate classical polarized Taub benchmark in notes/canonical-master-torus-graviton.md and D. Brill and S. Deser, “Instability of closed spaces in general relativity,” CMP 32 (1973). No homogeneous clock, Hamiltonian constraint or nonlinear physical-inner-product conclusion is inferred here.

Use zero background A, ε-Gaussian tubes, real Barbero γ and gε=λ ε^(3/2), λ>0. The equal-time local color diffusion from the true graviton connection is D=d(I+ttᵀ), d=λ²(1+γ²)/(256√π). Denote translation by T(y), actual positive free graviton Hamiltonian by H, number by N, invariant vacuum by Ω and momentum-zero projector by P=∫T(y)dy with normalized torus Haar measure.

## Unmarked bounded graph observables lose all nonconstant strong-limit information

For any fixed finite piecewise regular analytic graph and bounded continuous f of its actual ordered SU(2) transport, let fε be the bounded configuration multiplier. Define Aε=∫T(y) fε T(y)*dy and let m be the expectation of f in its previously derived independent anisotropic edge-diffusion law. Then Aε→m I **strongly**, and P fε P→m P strongly. In particular ||P(fε−m)Ω||→0. This is not operator-norm convergence; nor does it say no invariant states or no other invariant measurements exist.

For almost every relative translation the two embedded graphs are disjoint: the difference set of any two Lipschitz edge charts is a Lipschitz image of a two-dimensional parameter space, hence has zero three-dimensional volume. For these fixed displacements the actual two-graph critical diffusion limit factors. Fubini, translation invariance and bounded convergence give ||(Aε−m)Ω||²→0. At equal time Aε is a uniformly bounded multiplication operator on the Schrödinger spectral representation of the commuting real TT connection; bounded multiplication vectors are dense. Consequently the vacuum statement extends to strong convergence. The identity P fε P=Aε P is exact. Independently, P kills the entire one-particle sector since the omitted homogeneous moduli are not radiative k=0 gravitons.

## An invariant two-graviton signal survives at a computable renormalization

Take the single simple z-winding of length L, its **normalized fundamental** Wilson trace χε, and Ψε=(χε−〈χε〉)Ω. This is not the exponential of a scalar line integral. P₂ projects onto exactly two gravitons. Then

    lim ε⁻² ||P P₂ Ψε||² = e^(−dL) d² > 0.

In that joint momentum-zero, two-graviton component the conditional scaled *physical* energy E=εH has the limiting probability density

    (1/2) E³ exp(−E²/2) dE,   E>0.

The two momenta return with opposite signs; their energies add. This is **not** the independent two-fold radial convolution of the earlier unprojected Wilson readout. For the full centered trace the total surviving probability is also of order ε², with explicit positive coefficient given below. Thus the centered projection vanishes in ordinary norm but rescaling the state by 1/ε yields finite nonzero invariant two-particle mass. We assert a norm and spectral-measure limit, not strong convergence of these renormalized vectors in the original Fock space.

### Displaced two-graph calculation and localization of the group average

The trace of the winding is exactly invariant under base-point shifts along z (the group holonomy changes by conjugation). Haar averaging therefore reduces to normalized d²a/L² on the transverse torus. To resolve its leading connected signal set a=εu. Let c be real microscopic time (in e^(−icεH)), z a number-counting variable (in z^N). Define

    f(q) = 2 |q| exp(−|q|²)/π^(3/2),      ∫ f = 1  on R²,
    Cij(u,c) = 2d ∫ f(q) [I-qhat qhatᵀ]ij exp(i q·u - i c |q|) d²q,
    qhat = (qx,qy,0)/|q|.

The actual TT tensor contraction for a z line gives T_zi,zj=(I-qhat qhatᵀ)ij/2 after arclength integration sets the rescaled longitudinal momentum to zero. Normalizing to C(0,0)=d diag(1,1,2) fixes the displayed 2d. For the centered two-slot expectation, the exact limiting generating function is

    lim ε⁻² 〈Ψε, P z^N exp(−icεH) Ψε〉
      = e^(−dL)/L² ∫_{R²} [(1/4) tr exp(−z L Σij Cij(u,c) σi⊗σj/4) − 1] d²u.

One must subtract the **actual cutoff mean** in Ψε before scaling, not just the mean of the limiting Brownian transport. At real c=0 the exponent is Hermitian traceless; its normalized exponential trace is at least one and is strictly greater unless the cross symbol vanishes. At u=0 it is nonzero. This supplies a strictly positive, finite coefficient at z=1.

Here are the limiting and integrability steps. For each fixed u and c the contracted covariance between two arclengths of the parallel windings concentrates on their common arclength diagonal. Integrating the normal-to-curve scaled separation freezes the tangent and gives the Fourier slice C(u,c) above. At fixed nonzero c only the cross-slot contractions carry the physical phase; only cross-slot contractions acquire a factor z, by the actual Fock number expansion. In a shuffled common arclength Dyson series, internal pairings contribute each copy's scalar spin-half drift −dI/2. At a cross pair the generators are in distinct tensor factors and commute, so the two ordered halves supply their full covariance, even if a particular transverse/longitudinal entry of a half-kernel has an odd part. Distinct cluster times have bounded diffuse marginals, so separated pairings resum as the constant matrix exponential. The unshifted same-slot kernels have the usual symmetric straight-line half masses. This treatment keeps the physical SU(2) ordering and also applies to the complex microscopic Wightman kernel.

The rescaled three-dimensional absolute kernel is bounded by C_c ε⁻¹ times the lattice sum of (1+|(a,s-s'+nL)|/ε)^(-4), with all three spatial images included. This follows from the homogeneous degree-one TT symbol at zero and the Gaussian ultraviolet cutoff; on dyadic shells integrate by parts any fixed number >4 for fixed c. After one longitudinal arclength integral its cross-row bound is C_c Σ_{n∈Z²}(1+|u+nL/ε|)^(-3). On the primary rescaled cell this is at most C'_c(1+|u|)^(-3), an integrable two-dimensional majorant. The same-slot row bounds are uniform. In the centered ordered Wick series every term has at least one cross pair: extract this cross-row factor, then bound all remaining pairs by their uniform row norms. Summing ordered pairings costs only a constant times the convergent exponential series (a marked pair costs at most its order); equivalently divide the cross kernel by its row factor and use the common symmetric componentwise absolute majorant on the concatenated slots. This permits passing the expanding transverse-cell integral to R². The same proof is uniform on compact sets of the number tag z, or one can select exactly two cross pairings from the start.

### Exact m=2 coefficient, actual polarizations and energy law

The normalized trace of one doubled Pauli generator vanishes. The normalized trace of the product of two raw symbols ΣCij σi⊗σj is Σ Cij Dij by the Pauli trace identity. Thus extracting z² gives

    e^(−dL)/32 ∫ Σij Cij(u,c) Cij(u,c) d²u.

There is *no complex conjugation* at time c in this last product: the Fourier constraint q'=-q pairs momenta while the two positive Wightman energies add. The physical TT color contraction at opposite momenta is tr[(I-qhat qhatᵀ)^2]=2. With ∫ exp(i(q+q')·u) du=(2π)² δ(q+q'), the result is

    e^(−dL) d² π² ∫ f(q)² e^(−2ic|q|) d²q.

Here ∫f²=1/π². Normalizing at c=0 gives radial density 8 r³ e^(−2r²) dr, hence the stated density of E=2r. Convergence of characteristic functions and of the mass at c=0 implies weak convergence of the conditional energy law. As a cheap independent normalization check, the square-lattice Riemann sum for ∫f² at step 1/4 and indices |i|,|j|≤28 is 0.10132118364233778, compared with 1/π²=0.10132118364233778; the proof is the exact radial integral, not this check.

## What changes if an actual reference system carries the missing momentum?

For an ideal reference position x on the same compact torus, the kinematic state space L²(T³,dx;Fock) has the diagonal translation action Ψ(x)↦T(y)Ψ(x-y). Its invariant sector is exactly Ψ(x)=T(x)v, isometric to the entire graviton Fock space (normalized Haar). The multiplication family x↦T(x)fεT(x)* is invariant and under that isometry is *exactly fε*. Thus a genuine relative-to-reference measurement need not suffer the bare graph's averaging loss. If the reference has free energy E_ref(P_X), reduction replaces it by E_ref(-P_field); recovering the full unprojected graph signal is not free of recoil. This is an exact compact translation and ideal-reference statement, not a construction of backreacting Einstein matter.

**What the native module verifies.** ALTTTranslationRiggedPair implements both fundamental Pauli actions in four complex components, the general planar 2-slot crossing including both XY off-diagonal terms, its trace and its paired trace, and the exact two physical TT color projectors at arbitrary and opposite momenta. The spatial group average, concentration estimates, Fock-number tags, limiting energy distribution and reference reduction above are analytic proofs, not an all-orders Lean/Fock implementation.
