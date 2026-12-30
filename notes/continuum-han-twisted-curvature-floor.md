[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An explicit scale-invariant magnetic obstruction on actual physical Han lattices

Let U be the actual compact SU(2) links, σ_p their nearest center sign,
and assume this Z₂ plaquette field is closed (in particular this holds
on a sufficiently small admissible projective tube by cube Bianchi).
Do NOT assume it is exact. Its six periods ξ_ij∈F₂ are well-defined
independently of the chosen parallel ij-plane. On rectangular tori
with A_ij=n_i n_j and V=Πn_i define the actual weighted chord energy
 E(U)=Σ_{i<j} (A_ij²/V) Σ_{p||ij}|U_p−σ_p I|_quat².
On a cubic box all six prefactors equal one. There are 64 central
flux classes, one trivial, 35 nonzero of rank two and 28 rank four.
For EVERY one of the rank-four periods and ANY lattice size,
 E(U)≥1/1296.
This bound has no m- or lattice-extent-dependent constant, so applies
on the actual exponentially refined finite-PHYSICAL boxes as well.
It is a configuration/curvature bound, NOT an upper on the signed
integrated sector probability in a large physical box.

## How a noncommuting winding measurement forces curvature

For four unit quaternions G_i let e_ij=|G_iG_j−(−1)^ξij G_jG_i|.
For a rank-four alternating ξ, permute to ξ₁₂=1, then replace G_j,
j=3,4 by G₁^ξ₂j G₂^ξ₁j G_j. The formal alternating pairing makes
the first pair anticommute, the new second pair anticommute and four
cross pairings commute: the last sign is the nonzero Pfaffian
ξ₁₂ξ₃₄+ξ₁₃ξ₂₄+ξ₁₄ξ₂₃. Swapping any two of these unit words uses
at most 9 elementary swaps; bi-invariant chord norm and the central
signs give error at most 9 max e_ij, with NO assumption of exact
squares G_i²=1. If max e≤1/36 all canonical defects would be ≤1/4.
For quaternions (s_i,x_i) a plus defect is 2|x_i×x_j|, a minus one
is 2 sqrt(1−|x_i×x_j|²). The first minus pair within tolerance δ=1/4
implies |x₁|²,|x₂|²≥1−δ²/4 and |x₁·x₂|≤δ/2. Hence
 |x₁×y|²+|x₂×y|² ≥(1−δ²/4−δ/2)|y|²>|y|²/2
for y≠0, by the smaller eigenvalue of the two-vector Gram matrix.
The four plus requirements force |x₃|,|x₄|≤δ. But the last minus
requires |x₃×x₄|²≥1−δ²/4>δ⁴, contradiction. This proves the finite
1/36 separation in the genuine two-dimensional spin group, not an
unquantified non-realizability of a projective representation.

At EVERY basepoint x choose the four based straight wrapping links.
The ij commutator word bounds exactly one full A_ij plaquette plane;
the nonabelian telescoping writes it as an ordered product of
conjugated true plaquettes. Their central product is (−1)^ξij.
Triangle and Cauchy give e_ij(x)²≤A_ij Σ_(p∈plane(x)) |U_p−σI|².
Sum over pairs and AVERAGE OVER ALL x: each ij plaquette is in the
plane of exactly A_ij basepoints. Thus the six winding-sign losses
average to ≤E(U). At every basepoint at least one exceeds 1/36,
which proves the claim. A bound at just one basepoint would instead
lose a macroscopic area factor. Through the original row-vs-boost
gap inequality this also lower-bounds the corresponding actual
compressed fundamental loss plus squared intrinsic boost diameters,
up to fixed constants at bounded aspect.

## Real classes, explicit saturating Abelian configurations, signed finite-volume rates

Projectively flat SO(3) tuples either lie in a single rotation circle
(all SU(2) lifts commute) or a Klein four group of orthogonal
half-turns. The latter has generator labels w_i∈F₂² and sign matrix
ξ_ij=det(w_i,w_j). These are precisely the rank-two classes together
with zero: every nonzero rank-two alternating form factors through its
two-dimensional symplectic quotient. In particular each of the 35
rank-two classes attains E=0 by genuine nonabelian wrap links on a
periodic lattice. The multiplicities 35,28 also follow by enumerating
the six pair signs/Pfaffian. At FIXED even microscopic C, the preceding
four-toron shell proof consequently gives clearer actual signed rates:
probability mass of each admissible rank-two class divided by Z is
Θ_C(m^(-3/2)/log m); admissible rank-four classes are O_C(exp(−c_Cm))
relative to Z. For the two-sided rank-two estimate take a neighborhood
of an exact Klein tuple with that sign form. The earlier exact total
compact/angular codimensions give m⁻⁹⁄² on the four winds and
m^[-(9V−9)/2] on selected faces, plus all 21V boost dimensions.
For a lower keep nine true transverse wind directions ≤c/√m, all
other Gaussian widths and central bits in that measured neighborhood;
Haar gives precisely the same powers. Sign is nonnegative on the
whole good region and the complement exponentially suppressed at
FIXED C. The preceding rank-four floor and angular/boost caps give
the exponential upper at fixed C; it is not a large-volume pressure
estimate, since normalizing by Z on a growing torus costs extensively.

One can achieve finite positive E in any rank-four class with EVERY
individual projective plaquette angle going to zero. In fact the exact
minimum in a COMMON Abelian diagonal-link subgroup at any chosen ξ is
  min_Abelian E = Σ_{ξ_ij=1} 2 A_ij²[1−cos(π/A_ij)].
For a commuting configuration the residual eigenangles after removing
σ are in [−π/2,π/2], and sum on every odd plane to π modulo 2π. Use
convexity of 2(1−cos θ) and Jensen independently on each plane. To
attain the minimum set residual θ_ij=π ξ_ij/A_ij on all such faces,
placing a compensating −π ξ_ij at precisely the double-wrap square of
each parallel plane. The resulting REAL two-cochain is closed with
zero periods; hence is the exact curl of a periodic real link field.
Exponentiate those actual links in SU(2). All chosen signs are attained
(for periods ≥2); each residual is constant. Therefore the full SU(2)
rank-four cost has finite upper ≤6π² under any refinement — the
scale-invariant obstruction is not an extent divergence. The Abelian
minimum need NOT equal the nonabelian one.

There is also an original, genuinely finite-PHYSICAL Han background
amplitude measurement. In the same construction replace ξ_ij by fixed
integers k_ij of that parity, and use larger double-wrap compensation
−π k_ij so the compact spike SIGN is unchanged; compare any k,k'
of the same parity. Choose actual zero boosts on all sites and the two
periodic compact link configurations given above. For sufficiently
large periods they have identical central signs on EVERY face.
Writing W_m for the ORIGINAL measured full stack amplitude, on any
of Han's fixed physical aspect-ratio sequences
 (1/m) log |W_m(k)/W_m(k')|
 → −(π²/2)Σ_(i<j) (k_ij²−k'_ij²) lim[V/A_ij²].
Indeed τ_p=σ_p cos(π k_ij/A_ij), and the true high-spin/fundamental
occupation estimate gives W_p/|τ_p|^m equal to its EXACT local central
coefficient at that cutoff plus O(θ_p²), relatively uniform since
q>0. The same coefficient cancels between the two backgrounds even on
the O(area) negative sheets. Summing those higher-spin errors costs
O(ΣV/A_ij²)=O(1), hence zero after division by m. The cosine Taylor
remainder per m has total O(ΣV/A_ij⁴)→0. This compares TWO realizable
configurations, not an impossible flat representative of a rank-four
class. It recovers an Abelian continuum Maxwell action DIFFERENCE on
true LQG regulator backgrounds with fixed magnetic periods, not a
proof that these measure-zero configurations dominate any sector.
As one continuum check, for ξ₁₂=ξ₃₄=1, other zero, k=ξ, the projective
curvature is iσ₃π[dx₁∧dx₂/(l₁l₂)+dx₃∧dx₄/(l₃l₄)] on the rectangular
real torus: equal two plane areas make it self-dual and direct
−tr(F∧F)/(8π²) integration gives 1/2. It is twisted projective
curvature, NOT an ordinary smooth periodic SU(2) half-charge.
Stock 0662f0db checks all 64 Pauli sign classes, the actual F₂
commutator Pfaffian on all 256 two-row assignments, and rational
separation margins. Geometry and integral limits remain analytic joins.
