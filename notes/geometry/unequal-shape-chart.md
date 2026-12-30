[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Four completely independent spins: full physical shape chart

For raw doubled spins m=(a,b,c,d), T=(a+b+c+d)/2, the Gauss image
vanishes unless T is an integer and every m_i≤T. In the admissible
case set N=min(min_i m_i, T−max_i m_i), Q_ij=[z_i,z_j] and
U=Q_ab Q_cd, V=Q_ac Q_bd. On *any* coherent boundary the full
magnetic intertwiner output is exactly the polynomials

       E_m · P_N(U,V),       E_m=∏_(i<j) Q_ij^max(0,m_i+m_j−T),

where P_N is arbitrary homogeneous degree N. No division by E_m at
shape degeneracies. These N+1 polynomials, and no further hidden
channels, are the Gauss image, including every independent magnetic
bra on individual constituent slots. The symmetric treatment does not
assume pair-pair equalities. Thus a channel basis of the same size
which is seen to be independent is necessarily complete; dimension
from an abstract Clebsch–Gordan table is not needed.

Proof: in every nonzero labelled perfect matching, let e_ij be the
opposite-edge occupancies. For complementary pairs (ij),(kl),
e_ij−e_kl=m_i+m_j−T. Remove the compulsory occupancies everywhere:
the three remaining opposite pairs have matched exponents u,v,w with
u+v+w=N. Each actual determinant monomial is E_m U^u V^v (V−U)^w,
up to its magnetic orientation sign. This also covers vanishing
same-leg pairings and ports to arbitrary polarized bras by summing
all matchings of the exact magnetic projector.
UnequalShapeEnvelope.physical (c08217bd) proves the upper image.
UnequalShapeWitness (b4ec3bc6) constructs an explicit labelled
pairing for E_m U^(N−s)V^s for each 0≤s≤N and proves the formula
for N from raw spins and polygon admissibility alone.
Choose N+1 distinct rational chart parameters x outside {0,1};
the physical boundary has U=1,V=x and E_m≠0 at each. Actual Haar
Gram squared norm is a sum of squares over all labelled matchings.
If a linear combination had zero norm, the N+1 distinguished
pairing readouts force every Vandermonde moment of the coefficients
times E_m(x) to vanish, contradiction. The magnetic Gram is strictly
positive definite, not just formal polynomial independence.
UnequalShapeGram.full_rank (82e054bd). Extension of rational
matrix rank to complex Hilbert coefficients is ordinary scalar extension.

The known four-spin multiplicity is not being claimed as a discovery;
the reduction and rank test now act directly on the archived magnetic
projector and identify its actual shape parameters even for four
inequivalent external representations.

## Two independently measured shape operators and physical volume

Let n=N be the degree above, a=off01+off23, c=off02+off13,
e=off03+off12 and g=c+e. In the physical basis
E_m U^(n-b)V^b, the contraction M01=[01](∂0x ∂1y−∂0y ∂1x) has
diagonal λ₀−b(b+g+1) and sends b to b−1 with coefficient b(b+c).
M02 instead has diagonal η₀+b(2n+a+e+1−b) and sends b to b+1
with coefficient (n−b)(n−b+a). The constants are explicitly
λ₀=(off01+n)(off01+n+g+1), η₀=off02(off02+2n+a+e+1).
This is differentiation of an actual magnetic ket, not a 6j ansatz
or an arbitrary Jacobi fit. Directly differentiating a monomial in
the SIX determinant factors gives the diagonal, the positive hop
AC·BD→AB·CD, and a negative hop AD·BC→AB·CD. The latter cancels
on every reduced basis state because at least one of the forced
AD/BC occupancies is zero. Nor do the two hops survive at their
lower and upper boundaries. UnequalPhysicalContraction (2dc261fc),
UnequalBidiagonalGrasps (fa4becbb), UnequalMeasuredChart (fc44e53f).

The physical intermediate spin is j=b+g/2. UnequalCutIdentification
(b1cb30bb) verifies g=max(|m₀−m₁|,|m₂−m₃|), |c−e| gives the
other difference, 2n+g=min(m₀+m₁,m₂+m₃), 2n+g+2a gives the max.
All normalizations and parity therefore use raw input spins.
An eigenwave P_b(r) with P_b(0)=1 has successive coefficient ratio
−(b−r)(b+g+r+1)/[(r+1)(c+r+1)], terminates at degree exactly b,
and is nonzero there; these n+1 polynomials are a complete triangular
eigenbasis of the above physical Gauss image. Direct contiguous
identities give the actual two M02 transition coefficients
 −(n−b)(n+a−b)(b+c+1)(b+g+1)/[(2b+g+1)(2b+g+2)] and
 −b(b+e)(n+b+g+1)(n+a+b+g+1)/[(2b+g)(2b+g+1)].
At b=0 the second is zero by the endpoint equation, not by assuming
0/0 vanishes. The M02 diagonal is η₀ minus the sum of these
coefficients, since the zero-th coefficient of M02−η₀ vanishes.
UnequalJacobiWaves (529ce38e) and UnequalJacobiCrossing (72e72cd1)
kernel check the central and endpoint identities. The two operators
also satisfy a kernel-checked Racah double-commutator relation before
diagonalization (UnequalRacahBand d43b21ae).

Taking [M01,M02] drops the diagonal; raising/falling coefficients
are respectively u_b=(n−b)(n+a−b)(b+c+1)(b+g+1)/(2b+g+1) and
−v_b=−b(b+e)(n+b+g+1)(n+a+b+g+1)/(2b+g+1). Thus 4Q, differing from
this commutator by a unit phase and optional orientation sign,
has squared Jacobi link at level j=b+g/2 proportional to the two
actual triangular areas:
 (4j²−1) u_(b−1)v_b =
 b(b+c)(b+e)(b+g)(n+1−b)(n+a+1−b)(n+b+g+1)(n+a+b+g+1).
The eight factors are exactly Π_{xy=01,23}[(j_x+j_y+1)²−j²]
[j²−(j_x−j_y)²]. A distinct calculation eliminating the leading
three monomials of the cut wave checks that last formula directly
(UnequalLeadingLink 4e9eef80). This supplies a second direct
physical derivation of the four-spin spectral barrier, independent
of the oscillator/highest-weight argument in generic-four-spin-volume.md.
Primary spin-geometry literature reports the Heron matrix; our new
project milestone is the formal bridge, not a newly discovered spectrum.

**Verified spectral closure:** UnequalVolumeColumns (d8b24ac9) derives the above signed columns directly from both Jacobi-wave pair operators, including b=0 for all g. UnequalHeronCoordinates (6a19c68b) reconstructs both Heron triangles from the raw magnetic labels and UnequalMagneticVolumeGap.measured_gap (cc9387f8) starts with a nontrivial actual finite column eigenwave and derives |Q|≥[1+min(j₀+j₁,j₂+j₃)]/16 for x=4Q≠0, by the true characteristic endpoint and kernel-checked transfer budget. The zero mode is not excluded. UnequalMagneticPackets.raw_span/action01/action02 verify both actual derivative actions on every finite packet in E_m Sym^n(U,V). A fixed rational choice for magnetic coefficients does not constrain irrational eigenvalues: the spectral theorem allows every ordered field extension of the rationals. This closes the finite heterogeneous four-face spectral bridge, independently of a Wigner–Eckart embedding. Continuum saddle/functional calculus in the length limit is still analytic.
