[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Handedness at general unequal-spin nodes: exact symmetry vs. large-spin separation

Keep the oriented edges/faces labelled. The mirror input is complex
conjugation of the constituent spinors in the fixed Pauli basis, i.e.
reflection of the y component of each normal. Conjugating by a common
rotation has no effect after Gauss projection. For background and the
initial coherent tetrahedral convention see [Freidel–Krasnov–Livine](https://arxiv.org/abs/0905.3627)
and [Bianchi–Donà–Speziale](https://arxiv.org/abs/1009.3402); the labelled
mirror readout below is not a claim that parity is a dynamical symmetry
of any particular spin-foam amplitude.

## 1. Finite-spin, any cyclically symmetric configuration

Take any number of rings of r-fold cyclic orbits, with positive integer
slot weights m_i=2j_i constant within each orbit (they can differ
between orbits). Arbitrary fixed polar weights n_N,n_S are permitted,
even if one is zero; the total M is even. Ring heights and offsets
are arbitrary. Set ω=e^(2πi/r). In an affine spinor chart every
non-south slot (1,z) goes to (1,ωz), whereas the south representative
is the fixed (0,1). Diag(1,ω) multiplies south by ω before individual
normalization. In the crossed magnetic Haar numerator let the two
spinors coincide (one is the double-conjugated mirror). Relabelling
all slots does not change it. Covariance of the two determinants on
each of the M/2 bonds yields

    (ω²)^(M/2) H=(ω²)^n_S H.

Thus whenever n_N−n_S is nonzero modulo r the two handed packets
are *exactly orthogonal*. Under k-fold spin scaling the test is
r ∤ k(n_N−n_S). An equal-character outcome leaves the magnitude
undetermined, not automatically nonzero. PolyhedronAxialCharacter
checks the identity directly for any magnetic slot list with the
stated orbit permutation, not just regular tetrahedra. An unequal
spin five-faced example: north m=1, south m=2, three side spins m=1
at n_z=1/3. The polygon closes, gives non-coplanar normals, and has
the same two-residue exact selection as the regular tetrahedron.
Higher-valence examples may have independent twisted rings, not
related by a reflection once the faces are unlabelled.

Operationally let C permute the site orbits by one step. Equal spins
on each orbit make this a unitary. In SU(2) lift diag(1,ω) by the
scalar ω^(-1/2), and the projected ket has C-character
ω^(M/2−n_S), up to inverting the definition of C; its mirror has
the conjugate character. Readout of C's spectral projectors
separates the two states perfectly if they differ. In the r=3 case
the single Hermitian (C−C†)/(i√3) gives opposite eigenvalues ±1
in the differing sectors. A face transposition between equal spins j
is Σ_J (−1)^(2j−J) Π_J of its genuine pair Casimir (symmetric Schwinger
factor with 2j−J antisymmetric brackets). Thus C is implementable as
a word in pair-angle operators; no parity oracle. A separate real
pair-angle histogram cannot do this: all its real magnetic spectral
projectors are unchanged by complex conjugation. For k=3m in the
regular example the C readout is blind, although the optimal
discrimination error remains exponentially small.

## 2. Generic unequal-spin polyhedra with no exact symmetry

Let the fixed unit normals be n_i, multiplicities m_i>0, M=Σm_i,
Σm_i n_i=0. Let A=Σm_i n_i n_iᵀ, λ its smallest eigenvalue. For
positive spin dilations k for which kM is even, the closed normalized
coherent mirror overlap obeys

    |⟨Ĩ_k,Ī_k⟩| ≤ C k^(3/2) (1−λ/M)^(kM/2)

when the node is noncollinear. In particular *every noncoplanar*
labelled shape becomes exponentially distinguishable from its mirror,
not just regular configurations. If the normals lie in a plane through
the origin, a proper rotation agrees with the specified mirror on all
their directions (compose it with reflection in their span); the two
projected coherent rays coincide whenever nonzero. Thus the separation
tests genuine three-dimensional labelled handedness. This asymptotic
statement does not imply that one finite-spin scalar volume measurement
is sufficient.

**Proof from the actual magnetic integrand.** Parameterize SU(2) as
g=a I+i b·σ, a²+|b|²=1. In the chosen Bloch convention set
u=(b_z,a,−b_x). Then |u|²=1−b_y² and

    |⟨z_i|g|bar z_i⟩|²=|u|²−(u·n_i)².

This follows by multiplying the actual spinor and the two-by-two
matrix (MirrorHaarGeometry.cross_overlap); it is exact on the whole
quaternion sphere. Its weighted sum is M|u|²−uᵀAu≤(M−λ)|u|²≤M−λ.
Apply the arithmetic–geometric mean to all M constituent squared
amplitudes. The resulting uniform integrand bound is proven in
MirrorProductEnvelope.integrand, including the finite product inequality.
For dilation k raise to k/2. The numerator is then bounded directly
under normalized Haar integration. The two equal self-projection
probabilities have lower bounds c k^(-3/2) from the closed noncollinear
Haar saddle (coherent-boost-and-saddle.md). Dividing gives the result.
Regular tetra A=(M/3)I: the base is 4/9 for four unit slot weights,
and regular-tetra-mirror-overlap.md proves this exponential rate
is attained on a subsequence. General shapes need not saturate it.

An explicit certificate needs no numerical eigenvalue computation:
if three positive-weight directions n_a,n_b,n_c have signed triple d
and let w=min(m_a,m_b,m_c), then λ≥w d²/3. Indeed
d v=(v·n_a)(n_b×n_c)+(v·n_b)(n_c×n_a)+(v·n_c)(n_a×n_b).
Cartesian Cauchy–Schwarz and |n_i×n_j|≤1 bound
d²|v|² ≤3 Σ_(i=a,b,c)(v·n_i)²; all spectator costs are nonnegative.
This determinant-to-rate certificate is kernel-checked in
MirrorHaarGeometry.three_axes.

Scope: exact axial selection, actual Haar integrand and determinant
certificate are native Lean results. Haar integration, the asymptotic
normalized bound and the symmetry measurement interpretation are given
analytically. The axial rule is only sufficient; the arbitrary-shape
asymptotic gives a rate *bound*, not an equality.
