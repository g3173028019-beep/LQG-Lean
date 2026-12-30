[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A real volume bracket is nonzero on the flat-A curved vacuum; a localized inner lapse has an exact skew correction

This addresses the canonical step used before quantizing the Lorentzian Hamiltonian. Vanishing Euclidean scalar curvature density at a phase-space point is not vanishing of its Poisson bracket with the volume. On the constructed intrinsically Euclidean, pure-gauge Barbero nonflat vacuum, the authentic Euclidean Hamiltonian and the naive scalar Wilson readouts are both zero/constant, but their *first volume responses are different*. A second bracket also spells out what goes wrong if a nonconstant inner lapse is substituted into the usual global identity.

## Conventions and the true bracket

Use {A_a^i,E^b_j}=κγ δ_a^b δ^i_j δ, A=Γ[E]+γK, oriented smooth nondegenerate triad, V=∫√q, and

    H_E[N]=(1/κ)∫ N e_i∧F^i(A).

This is the standard 1/(2κ) EE F/√q density. Use a closed slice, or compactly supported smearing/variations with all displayed boundary terms justified. For a noncompact end it suffices to use a compactly supported volume weighting equal to one throughout the support of N and tested variations. Let Kbar[N]=∫N K_a^i E^a_i. At fixed E,

    δ_A H_E[N]=(1/κ)∫ D_A(N e_i)∧δA^i,
    {H_E[N],V}=(γ/2)∫ e_i∧D_A(N e^i)=γ² Kbar[N].

There is no dN term because e_i∧dN∧e^i=0. Torsion-free Γ gives D_A e=γ[K,e] and e_i∧[K,e]^i=2 tr K vol_q. The same normalization follows by differentiating the preceding finite volume-flow curvature formula B_z=B₀+γ z[(tr K)I−K]+z²I at z=0.

In the nonspherical pure-gauge example the actual tr K=7/(6γ) at the designated point. A nonnegative N with sufficiently small support there gives H_E[N]=0 but {H_E[N],V}≠0. By contrast, at a flat SU(2) connection in a simply connected patch the differential of **every normalized ordinary closed Wilson trace** vanishes: first-order perturbations of an identity SU(2) holonomy are traceless. Consequently any finite C¹ function of those scalar traces and A-independent electric measurements has zero bracket with V there. Such functions cannot approximate the actual H_E with convergence of its volume derivative on this datum. This does not exclude a singular nonuniform limiting prescription. In [Thiemann's actual QSD construction](https://arxiv.org/abs/gr-qc/9606089) the loop *matrix* is contracted with a short-edge volume-bracket insertion: its differential retains the traceless curvature-direction information that a scalar trace alone throws away.

## What changes for a nonconstant lapse in the inner bracket?

At constant N=1, δ Kbar[1]/δE^a_i=K_a^i and the standard second bracket is {A_a^i,{H_E[1],V}}=κγ³ K_a^i in these conventions. For general N, vary at fixed A:

    δ_E Kbar[N]=∫N K_a^i δE^a_i − (1/γ)∫ N E^a_i δΓ_a^i.

Varying the torsion-free structure equation gives the key exact identity E^a_i δΓ_a^i d³x=(1/2)d(e_i∧δe^i). Integration by parts now leaves +(1/(2γ))∫dN∧e_i∧δe^i. In an oriented orthonormal coframe, twice the coframe variation is tr(δE)I−2 δEᵀ. Substitution, or covariance from that frame, gives the doubled-bracket coframe tensor

    ℒ_a^i=(κγ³)^(-1){A_a^i,{H_E[N],V}}
         = N K_a^i + (e_a×grad N)^i/(2γ).

Here grad N is soldered into the same oriented internal frame. The added term is antisymmetric after contracting with another triad leg. Consequently sym ℒ_ab=N K_ab exactly even for localized N, and choosing N identically one near the observation point recovers the standard unweighted expression there.

One must not, however, square this *unsymmetrized* ℒ as though it were NK. For the actual antisymmetrized Lorentzian contraction,

    (tr ℒ)²−tr(ℒ²) = N²[(tr K)²−tr(K²)] + |grad N|²/(2γ²).

The cross term between a symmetric and a skew matrix has zero trace, while tr(skew²)=−2|grad N/(2γ)|². Thus even on the genuine curved pure-gauge data where the physical vacuum extrinsic scalar happens to vanish, an uncorrected two-locally-smeared-bracket replacement produces a positive artificial derivative contribution wherever grad N≠0. This is a normalization/localization diagnostic, **not** a counterexample to the standard QSD operator with unit inner lapse and an external physical smearing. Neither an anomaly in the quantum constraint algebra nor convergence of any chosen regulator follows from this classical calculation.

**Formalization.** ALLocalizedThiemannBracket checks the signed coframe/triad variation and lapse-gradient row for a completely arbitrary densitized-triad variation, the exact repair by symmetric projection, its complete quadratic error, and the Euclidean first-bracket trace polynomial. Continuum functional differentiation, compact-support integration by parts and comparison with the SU(2) loop functional are analytical.
