[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite-volume Brown clock seen by ordinary Wilson loops at fixed Planck constant

The exact spin-1/2 four-rod tube of canonical-dust-tube-clock-activation.md also activates the unmodified Brown–Kuchař clock on a controlled range of the actual HLL couplings. The readout for either clock can be made using the usual closed-loop holonomies and the prepared AL volume, rather than a freely posited projector on a final spin network. No deformation of the Hamiltonian, spin truncation, or recovery of a classical metric from a single spin is used.

## The Brown difference, rather than the Gaussian square

Fix the rightmost HLL ordering, ħ, κ and auxiliary lattice unit a; β>0 and λ=2Λ/κ. On the same normalized gauge-invariant tube ψ and one of its occupied vertices, the physical operators at β=1 give E=C₀(1), L=C_L(1), D_a=C_a(1)/2 and V₁. The published definition has dimensionless p=i(ħκ/a²)R/2 independent of β; Q scales as β³, V as β^(3/2), C₀ as β^(1/2), C_a as β^(−1/2), K as β⁰ and C_L as β^(−3/2). These powers follow directly from [Han–Li–Liu, Eqs. (29)–(36)](https://arxiv.org/html/2005.00883v3#S2.SS2), not from rescaling a state at the same time. In all comparisons the spin labels, Haar normalization and material graph are FIXED. The β³ scaling of Q is not the β^(3/2) scaling of V.

Set a₀=||Eψ||²>0, c=||Lψ||², d=Σ_a||D_aψ||², r=Re⟨Lψ,V₁ψ⟩ and v=||V₁ψ||²>0. The strict lower bound a₀>0 is the genuine exterior one-plaquette calculation on the two singlets in the previous result. By the parity support of that calculation Eψ is perpendicular to BOTH Lψ and V₁ψ, for any sizes larger than the support range. Lψ need NOT be perpendicular to V₁ψ. On the finite-spin core, the actual signed radicand T=C†C−ΣD_a(β)†D_a(β) therefore satisfies exactly

    β³ ⟨ψ,Tψ⟩ = a₀ β⁴ − d β² + ||(1+β²)Lψ + λβ³V₁ψ||².        (1)

At fixed β, this is a real quadratic in λ with leading coefficient vβ⁶>0. Thus at most two λ can give a zero signed expectation. At fixed λ≠0, expanding (1) gives a degree-six polynomial in β, leading coefficient vλ²>0; at most six positive β can give zero. At λ=0, one has the tighter identity with B=β²,

    β³ ⟨T⟩ =(a₀+c) B² +(2c−d) B +c.                         (2)

So at most two positive β can fail this activation witness in zero cosmological constant. All β>sqrt(d/a₀), for EVERY real Λ, have strictly POSITIVE signed expectation by (1). Conversely no zero of (1) implies that Tψ vanishes. The test can certify an actual nonzero clock if (1) is negative too, because the original quantum HLL clock takes the fourth root of T†T. That statement is not the identification of a purely ordinary positive-radicand state. A strictly positive signed mean does not mean the whole packet lies in a joint positive spectral subspace. No numerical determination at the phenomenological β has been inferred from an unknown coefficient.

If (1) is nonzero at even one occupied site, the corresponding original local clock h=(closure(T)†closure(T))^(1/4) has positive mean. All the finite-band bounds and proper-time witness of the previous Gaussian argument apply with this Brown T. For nonzero positive mass density along a periodic tube only ONE translated corner type needs activity; one thus need not multiply the number of possible exceptional parameters by four. For all four local signed means to be positive simultaneously the sufficient bound is the maximum of their four sqrt(d/a₀). Idle sites annihilate the state, and locality gives O(n) total variance on the tube exactly as in the previous proof. These are special spin-network preparations; a common kernel of all full-theory constraints is not asserted.

## Preparing and reading the phase with geometric operators

Label the two neighboring x-slices by 0 and 1. At each vertex the epsilon-pair intertwiner pairs the positive x leg with its y rung, and its negative x leg with its z rung. Trace a wire through the two actual rungs. In (slice,y,z) bit order it visits 000,100,101,001,011,111,110,010,000. The eight distinct links use the four x rods across this interval, the two y rungs at its start and the two z rungs at its end. Each translated eight-link crown Γ_i shares vertices, but no links, with its neighbors. Together the n crowns use each nonzero-spin link of the four-rod network exactly once. Contracting fundamental SU(2) matrices with epsilon-pair singlets therefore gives, up to the fixed phase convention,

    ψ(h)=∏_(i=1)^n tr_(1/2) Hol(Γ_i;h) ,      W=M_ψ.

Reversed arrows are the inverse matrices, not new links. Each crown holonomy has Haar distribution, independently for the different crowns. A fundamental character has Haar mean zero and squared Haar norm one; hence this product is already normalized, real, orthogonal to the vacuum Ω=1 and satisfies WΩ=ψ, W=W†, ||W||≤2ⁿ. It is an ordinary product of closed Wilson-loop multiplication operators. This identification uses the actual pair-singlet construction, not a generic spin-network state with a postulated measurement.

Prepare (Ω+ψ)/sqrt(2), whose only material-volume eigenvalues are exactly 0 and V_T=4nν sqrt(sqrt(3)/2). The two bounded AL volume phase pulses exp(±iπ V_tot/(2V_T)) produce (Ω±iψ)/sqrt(2) exactly. Let each preparation undergo the *same forward* physical HLL proper time t, and measure W. Subtract the two means (minus preparation first) and halve. Since Ω is stationary, all diagonal terms cancel even if the evolved tube has spread through arbitrary spin and volume sectors. With the inner product linear in its second slot the result is exactly Im⟨ψ,exp(−itH/ħ)ψ⟩; reversing the subtraction reads −Im. Consequently where the activation test holds, the magnitude of this difference at t=ħ m/S is at least m²/(2S), with the positive finite m and finite second-moment upper bound S from the preceding note. The experimental range of W grows at most exponentially in the length of a single tube; this argument does not promise uniform shot noise for a long tube. No identification of abstract sector quadratures with elementary area/volume measurements is needed.

The Lean file checks the eight actual edges/axis types, the denominator-free two-parameter polynomial tests and the exact cancellation of backgrounds. The spectral activation, Wilson factorization and proper-time readout are analytic consequences of the explicit original matrix elements; they are not claimed as a fully mechanized operator-domain theorem.
