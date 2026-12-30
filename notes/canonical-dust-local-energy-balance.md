[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact original quantum local energy balance and fixed-energy redistribution bound

The genuine original positive HLL sum yields a rigorous local energy continuity law in integrated form, even though its local fourth roots may have different unbounded domains and need not commute. More importantly a quantum state with an excessively narrow original total proper-energy spectral band cannot realize a nontrivial local dust-energy redistribution at a fixed ordinary proper time. This constraint is independent of graph size, spin tails, continuum approximations or the details of the regular packet construction. It addresses the difference between holding the physical total mass fixed (as a classical value or narrow expectation) and incorrectly replacing the actual propagating quantum states by exact or excessively sharp energy eigenstates.

## Physical support and integrated energy currents without an assumed common product domain

Use the original positive form realization `h_v=(T_v^* T_v)^(1/4), H=Σ_form h_v` established in canonical-dust-physical-root-approximation.md. Each actual signed primitive T_v,0 depends on finitely many edge factors within a fixed material graph radius: the global K sum in a nested commutator contributes only from overlapping local words (the earlier exact stencil support bound applies). On the full tensor-product holonomy representation its closure is the corresponding localized closed operator tensored with identity on the remaining edge factors. Indeed finite spin-network tests there are tensor products of local finite-spin cores and passive finite-spin tests; tensoring the local graph-norm core with the dense passive subspace gives this minimal closed support realization. The local positive fourth root from its adjoint product consequently acts on that same tensor factor, with spectral functions commuting strongly with those of any disjoint support root. These invariant operators restrict to the actual Gauss subspace, preserving the disjoint-support commutations. This is a statement about spatial support of the local operator, despite its possibly unbounded spin shifts after the positive root.

For the bounded monotone regularization h_v^(ℓ)=ℓ h_v/(ℓ+h_v), let H^(ℓ)=Σ_v h_v^(ℓ) and ψ_ℓ(t)=exp(−it H^(ℓ)/ħ) ψ. All these are bounded generators, and each local regularization keeps precisely its original spatial support. Define

    e_v^ℓ(t)=〈ψ_ℓ(t),h_v^(ℓ)ψ_ℓ(t)〉,
    I_(w→v)^ℓ(t)=(i/ħ)〈ψ_ℓ(t),[h_w^(ℓ),h_v^(ℓ)]ψ_ℓ(t)〉.

These are real currents with antisymmetry I_(w→v)=−I_(v→w), and vanish for disjoint material supports. The exact ordinary-time derivative equals Σ_w I_(w→v)^ℓ. For ANY set A of material vertices the internal contributions cancel algebraically, yielding

    e_A^ℓ(t)−e_A^ℓ(s)=∫_s^t Σ_(v∈A,w∉A) I_(w→v)^ℓ(u) du.     (1)

Only actual overlapping finite stencils cross the cut. There is no replacement of the genuine nested non-Abelian Hamiltonian by a nearest-neighbor toy model.

For the actual unbounded positive form sum, take any fixed input ψ with finite TOTAL energy form E=q(ψ)<∞. Let ψ(t)=exp(−itH/ħ)ψ. The already proved monotone form convergence implies uniform state-norm convergence ψ_ℓ(t)→ψ(t) on every compact real proper-time interval, and the total bounded energy expectation is conserved for each ℓ, tending to the exactly conserved original E. For a precise local form limit, take any times t_ℓ→t in the compact interval. For each fixed k and ℓ≥k,

    e_v^ℓ(t_ℓ) ≥〈ψ_ℓ(t_ℓ),h_v^(k)ψ_ℓ(t_ℓ)〉
                     →〈ψ(t),h_v^(k)ψ(t)〉.

Taking k→∞ yields liminf e_v^ℓ(t_ℓ)≥e_v(t), where e_v(t)=||h_v^(1/2)ψ(t)||² is the actual form expectation. Summing over the finite graph and using exact convergence of the conserved total energies forces convergence for EVERY v, because all terms are nonnegative and their sum has exactly the correct limiting value E. Also the true e_v(t) are continuous: the original unitary is strongly continuous in the total energy form norm (H^(1/2) commutes with it), and every q_v≤q_H. This compactness-of-times argument proves UNIFORM local energy form convergence on the full compact interval. Taking the limit of (1) now gives the actual local energy balance:

    e_A(t)−e_A(s)= lim_(ℓ→∞) ∫_s^t Σ_cross I_(w→v)^ℓ(u)du.      (2)

Equation (2) is an exact integrated flux through the original finite-range cut, with no unproved product domain for the unbounded h_w h_v. In general it guarantees only the net integral summed across the cut, not a pointwise or individually converging unbounded pair current. The latter would require additional domain bounds. Bounded regularizations have the exact local continuity equation; the finite form-limit removes the regularization and gives a physical net-cut flux on the genuine energy-conserving evolution. Neither exact per-vertex charge conservation nor a graph-independent finite propagation speed follows from this result. The interval limits here are at fixed graph and ħ, exactly as in the rigorous finite-matrix approximation. Mixed finite-energy states follow by the same positive trace argument or purification.

## Intrinsic local-energy POVM for the actual physical form sum

There is an exact construction which avoids even the cut-current product domain. On the nonzero physical energy Hilbert subspace K_+=(ker H)^⊥ define a sesquilinear form on Ran(H^(1/2)) by

    〈H^(1/2)u,F_v H^(1/2)w〉 = q_v(u,w),
    q_v(u,w)=〈h_v^(1/2)u,h_v^(1/2)w〉.

It is well-defined: all u in ker H have q_v=0 by positivity. Cauchy-Schwarz of q_v and q_v≤q_H gives absolute bound by ||H^(1/2)u|| ||H^(1/2)w||. The range is dense in K_+, so the form extends to a unique bounded positive effect 0≤F_v≤I on K_+. Because the original form sum equals H exactly,

    Σ_v F_v=I_(K_+).

This is a true normalized local-energy POVM, constructed from the actual original positive site energies without commuting their spectral projections. It is distinct from a joint measurement of all local h_v. Its physical probability interpretation is size-biased energy: for a normalized input ψ of positive finite total energy E, let φ=H^(1/2)ψ/√E. Then φ(t)=exp(−itH/ħ)φ and e_v(t)/E=〈φ(t),F_v φ(t)〉. For a mixed normal state ρ with finite positive E=Tr(H^(1/2)ρ H^(1/2)), write A=H^(1/2)ρ^(1/2) as a Hilbert-Schmidt operator and σ=AA^*/E. This is its normalized energy-weighted density operator, evolving with the SAME original unitary. Trace probabilities Tr(σ(t)F_v) exactly equal the fractional local original positive energy. No unbounded inverse H^-1/2 on zero modes is used.

For a material subset A, F_A=Σ_(v∈A)F_v is again a positive contraction, f_A(t)=e_A(t)/E∈[0,1]. It need not be an exact projection. If σ has finite energy variance ΔH_σ²=Tr(σ H²)−Tr(σ H)^2 (e.g. ρ lies in a true compact H spectral band), purify σ into the original Hilbert space tensored with a passive reference. The purifying vector is in Dom(H⊗I) and its actual variation of the bounded F_A is given by the quadratic form of the centered commutator; there is no assumption that F_A maps the vector into Dom H. Cauchy-Schwarz yields

    |d f_A/dt| ≤ (2/ħ) ΔH_σ [Tr(σ F_A²)−f_A²]^(1/2)
                ≤ (2/ħ) ΔH_σ sqrt(f_A(1−f_A)),

using F_A²≤F_A. This is a rigorous original energy-redistribution speed limit in true physical time, independent of graph dimension. Integrating (or taking a continuous endpoint limit of the inequality in the interior) gives

    |arcsin sqrt(f_A(t))−arcsin sqrt(f_A(s))|
                         ≤ (ΔH_σ/ħ)|t−s|.                    (3)

In particular |f_A(t)−f_A(s)|≤(ΔH_σ/ħ)|t−s|. As this holds for every subset, it also bounds the total variation distance between the entire normalized energy distributions at the two actual times, with no factor proportional to number of sites or edges. For mixed states the same argument acts on the purification and uses precisely the energy-weighted variance; in terms of the input its finiteness requires the corresponding third energy moment. All compact-band inputs meet it automatically.

## Consequence for finite physical proper energy and time-dependent matter geometry

If the actual original Hamiltonian spectral support of ρ lies in [M−δ,M+δ] (intersected with positive energies), the energy-weighted state has the same support and ΔH_σ≤δ. Thus a state of exact conserved energy or an o(ħ)-width band cannot realize an order-one change in any fraction of local original energy over a bounded proper-time interval. A fixed nonzero observed change c in a material region over a true interval Δt imposes

    δ ≥ ħ |arcsin sqrt(f_A(t))−arcsin sqrt(f_A(s))|/Δt
      ≥ ħ c/Δt.

This is valid for every fixed graph and microscopic ħ and uniform across graph sequences. Energies need not diverge, geometry can remain finite or not, and no appeal to a large-spin wavepacket is made. It does not say finite energy bounds area or geometry velocities; those can have distinct tails, as previously shown. It addresses local **energy itself** under its own positive Hamiltonian. In a broad-band state with given mean total mass the speed limit uses its actual variance instead; energy expectation alone gives no such narrow spectral-width conclusion.

Apply the criterion to the actual nonuniform Gaussian material-mass redistribution in canonical-dust-material-mass-refinement.md: on the strict signed physical continuum branch the original local positive scalar mass converges to the material-energy density (the graph root and physical units were explicitly calibrated). That verified genuinely inhomogeneous positive-mass history at fixed total mass and initial physical volume has a nonzero, regulator-independent change in a certain normalized region mass after a fixed nonzero proper-time interval. Any actual quantum-to-GR preparation reproducing that change MUST obey (3) for the true local positive energy effects, so it cannot also be squeezed into an absolute o(ħ) total-H spectral window. This is entirely consistent with usual localized semiclassical packets whose absolute widths vanish in physical units but remain larger than, or at a nontrivial multiple of, the microscopic action divided by the relevant real time. It makes precise why a demand for exact quantum energy eigenstates at fixed physical mass is not innocuous in a propagating dust comparison. We have not claimed that reproducing all such classical histories has the minimal bandwidth of this necessary inequality or that a sharper sufficient uniform quantum-to-GR estimate follows.

**Proof scope:** stock Lean checks finite antisymmetric current cancellation, positive-effect variance and exact spectral-width inequality coefficients. Actual localized support, positive form convergence, mixed energy-weighted POVM construction and the noncommuting proper-time speed limit are analytic proofs on the original form sum above.
