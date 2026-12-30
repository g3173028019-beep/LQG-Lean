[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Handedness locking and an exact negative triple shape insertion in the uncut Lorentzian Wilson band

Take the actual 24-four-simplex Wilson-to-same-Wilson boundary matrix element at zero horizontal punctures in uncut-positive-wilson-volume-law.md. Take the same half-spin Wilson loop on each cap, q=4 or 6, and arbitrary fixed finite real γ. Ordinary face weights, internal sums and Lorentzian EPRL kernels are unchanged. The normalized volume readout has a genuine nonzero weight at its lowest positive reading V₀=3^(1/4)/2. Conditional on this reading, signed tetrahedral handedness measured in a consistent ordering is *exactly locked* around the ring, with both signs equally likely. But three different ordinary pair-spin-zero tests at three different side tetra have the strictly NEGATIVE normalized transition matrix element −1/16. These facts coexist because the transition functional is positive on particular subalgebras, not a positive state on the whole tensor product of tetra shapes.

## Ring reduction uses actual noncompact transfer

Put the spectral projection onto a positive ring volume at one of the q tetra. Distinct positive eigenvalues [j(j+1)]^(1/4)/√2 select j=k>0 on the entire ring and exclude all k≠j and the vacuum. Positivity of the selected coefficient follows from the positive definite theta Gram, including at j=1/2. For operators A₁,…,A_q in the true two-dimensional four-valent intertwiner space, the exact conditional normalized matrix element is

    L_j(A₁,…,A_q)=Tr(A₁G A₂G … A_qG)/Tr(G^q).

Each G is the same reflected four-path noncompact theta-cell Gram, not a model Hamiltonian or a heat kernel. Follow the ordered strands left loop/right loop/disk/singleton used in two-four-wilson-transfer.md; change the local label conventions together with all transported insertions if a different tetra orientation is chosen. Unit cup conventions cancel in the closed contraction; for the real symmetric pairing projectors below an adjoint/transposition cannot change an individual insertion. The other 24−q cells, strictly positive normalization and face weights cancel from this ratio. The projection may be put on a tetra not used for the three shape tests.

Interchanging the two equal half-spin paths permutes two of the three integration midpoints and preserves all their spherical factors, integration measures and true transfers. It conjugates both junctions by the same strand swap. The choice of gauge-fixed midpoint is immaterial: fixing the third midpoint or replacing it by any other gives the same invariant integral. Thus in the ordinary coupled (cut spin 0,1) basis G is diagonal diag(λ₀,λ₁) with λ₀,λ₁>0; the two eigenspaces are separated by the two swap parities. With all paths at j=k=1/2, permutations of the three length-two paths are symmetries. Commuting with the swap of the first two preserves the antisymmetric-pair line for pairing a and its orthogonal complement. Commuting with the swap of the first and third preserves the analogous line for b. The two singlet lines are distinct and not orthogonal (overlap magnitude 1/2 below), so a Hermitian two-by-two G preserving both is a scalar. This argument uses actual midpoint symmetry, not an assumption that Lorentzian damping is isotropic for arbitrary spin.

## Signed readout of Q, not just its modulus

Use χ=Q/|Q| on the positive-volume two-cut sector. In the conventional real recoupling basis the signed grasp is a purely imaginary off-diagonal Pauli matrix times √[j(j+1)]/2. At distinct side tetra choose the local sign of the grasp by the one transported strand ordering. Any reversed convention simply changes the labels on that site. In the χ eigenbasis the transfer diagonal entries are a=(λ₀+λ₁)/2, and off-diagonal entries are conjugate, of magnitude |λ₀−λ₁|/2. A sequence of measured signs ε around the ring has F sign changes, necessarily even (and identical numbers of + to − and − to +). The conditional entries therefore form a genuine nonnegative normalized distribution:

    h=|λ₀−λ₁|/(λ₀+λ₁),
    Pr(ε₁,…,ε_q | V=v_j)=h^F / [(1+h)^q+(1−h)^q].

The convention 0^0=1 is appropriate. The one-point mean vanishes. At separation t the conditional two-point mean is [λ₀^t λ₁^(q−t)+λ₁^t λ₀^(q−t)]/(λ₀^q+λ₁^q). This is the exact finite zero-field Ising ring *form* for this selected physical shape readout, not a thermodynamic phase transition. At j=1/2 G is scalar; only the two constant sign strings survive, each with probability 1/2, independently of γ. At larger j the result does not assert λ₀≠λ₁ or predict the value of h.

## Three locally positive, distinct-site shape tests

At V₀ the selected legs really all have spin 1/2. Take the three possible pairings on their common ordered legs and let P_a,P_b,P_c be the rank-one projections onto their pair spin zero, equivalently spectral projections of (J_i+J_l)². They are positive local projectors, with the conventional unit real tensors

    a=ε₁₂ ε₃₄/2,       b=ε₁₃ ε₄₂/2,       c=ε₁₄ ε₂₃/2.

They satisfy a+b+c=0, with (a,b)=(b,c)=(c,a)=−1/2. These signs do not depend on a choice of vector phases in the final cyclic contraction. Select three different side tetra in their ring order and test a at the first, b at the second, c at the third; identity elsewhere. This is a product of commuting positive projectors on the kinematical tensor product of the three *different* tetra; no incompatible consecutive measurements on a single tetra have been substituted. Since the noncompact G is scalar at this physical level,

    L₁/₂(P_a,P_b,1,…)=|⟨a,b⟩|²/2 = 1/8,
    L₁/₂(P_a,P_b,P_c,1,…)=⟨a,b⟩⟨b,c⟩⟨c,a⟩/2 = −1/16.

Before conditioning the extra volume-projected three-shape insertion is also strictly negative: it is −1/16 times the strictly positive normalized V₀ weight, not a cancellation of unknown high-spin terms. The three local tetra tests are gauge invariant. These particular shape directions attain the sharp lower bound for three real projectors in this two-level trace. Indeed if n,m,l are the unit Bloch vectors of real projections, coplanarity kills the imaginary triple product and Tr(P_nP_mP_l)/2=(1+n·m+m·l+l·n)/8=(|n+m+l|²−1)/16≥−1/16. The physical recoupling lines give a closed 120-degree Bloch triad.

Thus one cannot assign a joint positive probability to all such local shape insertions using this normalized *unreflected transition amplitude*, even though the volume-only algebra and the identically oriented signed readouts admit bona fide positive laws. This is not a negative Born probability, a failure of a reflected positive norm, a contradiction in LQG, or a theorem for a general curved boundary. WilsonOrientationReadout.lean checks the exact four-leg integer singlet tensors in all 16 magnetic states, Schouten relation, cyclic negative trace, positive two-test contraction and the elementary closed-sign identity. The use of noncompact midpoint symmetry, contact positivity and cut-free EPRL sewing is the analytic part of the proof.
