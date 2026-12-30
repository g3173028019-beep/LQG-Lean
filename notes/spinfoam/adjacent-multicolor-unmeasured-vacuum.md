[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine adjacent multi-color outgoing vacuum amplitude with full radial noncancellation

This is independent of the preceding seam-tail upper certificate. At h=0 and complete input vacuum, we construct an actual broad three-parameter family of output spin networks attached to TWO ADJACENT primal link vertices (not disjoint independent loops). Every physical radial spin and every side tetra identity is retained. For integer macro colors A,B,C with A>=2B, B growing, and |C-A|<=B/2, a genuine full amplitude lower is
    |<m(A,B,C),T_0 0>| >= c_gamma A^(-11) B^(-15/2) .
The proof uses exact coordinate-permutation reflection pairing of ALL 24 local amplitudes at EVERY allowed radial tuple, rather than hope that an isolated positive j=0 term survives. The two cells touching the common edge are genuine mixed theta Grams in the selected lower term, and a new unequal-scale strict edge-Gram estimate makes the result uniform when B/A tends to zero. This is an example of positive full outgoing multi-color geometry, not a claim that arbitrary full spin-foam transitions are positive or that different area measurements are statistically independent.

## 1. Actual adjacent support and rank-preserving reflection

In the twisted 24-cell link let x=1 (rank one, degree six, a seam boundary vertex), and y=3 (rank two, degree four). They share the true primal edge (1,3); the two incident triangles are genuine four-cells with one common output slice face. On the outgoing cap use labels
    A on the five edges incident x but not y,
    B on the three edges incident y but not x,
    C on (x,y),
    zero on all other edges.
The input cap and every equator puncture are vacuum. The output cap Gauss invariants are unique: bivalent on a triangle containing exactly one of x,y, trivalent (A,B,C) on each triangle containing both, and the vacuum elsewhere. Integer choice and the triangle condition ensure actual fusion. The other twelve primal vertices have a connected induced graph (exact finite check).

Thus by the true inactive side Gauss equalities all twelve remaining longitudinal spins are ONE j. There are two remaining singleton radial labels k_x,k_y, summed unrestricted subject to the actual side conditions A in k_x tensor j, B in k_y tensor j, C in k_x tensor k_y. All side tag spaces are unique because input slice spin is zero. Hence the full 14-spin radial sum reduces to these THREE real spins; no active side tag has been dropped.

A useful general sufficient condition for outgoing vacuum noncancellation is the following. Keep integer output slice labels invariant under a nontrivial transposition of the four coordinates, and suppose every connected component of the zero-output-edge primal graph is invariant under that coordinate permutation. Then every admitted radial tuple is invariant too because on each such connected component Gauss forces one common spin. Every physical link triangle is a complete proper chain of the four bit axes, so a nontrivial coordinate transposition has NO fixed cell and preserves all ranks and therefore the local role ordering. Choose the real unique exterior and side tag conventions compatibly under the permutation. Every pair of vertex scalar amplitudes is identical (or conjugate in another compatible convention). The full orientation phase is also harmless here: integer slice labels have epsilon=1, the side Gauss parities with integer output colors and vacuum input force all radial spins to have the SAME half-integer parity across the connected primal graph, and the canonical radial wedge reversal count is 36 in total (half the face degrees) even. Thus the actual product of all scalar cell amplitudes is nonnegative, without assuming any one generic local K4 coefficient is itself positive. This sufficient condition relies on the earlier actual real magnetic orientation and true face cyclic identities; it does not apply to arbitrary nonreflected output colors or multichannel tag sums.

For the adjacent family above, choose the coordinate swap of bits 4 and 8. It fixes both x=1 and y=3, permutes the remaining twelve vertices, and every output slice color and admitted radial tuple is invariant. The inactive graph components {x},{y},rest are individually stable. Thus the genuine ordinary full radial expansion of this particular outgoing matrix element is a sum of products of twelve real squares with their positive face weights. In particular the two mixed cells on the actual common edge are paired, but this pairing is true for all 24 cells, not merely for those two. The uncut summability theorem ensures ordinary convergence. This gives a noncanceling ADJACENT multi-color family rather than the earlier one-vertex Wilson trace or disjoint independent-vertex loops.

## 2. Actual j=0 term, including the two interacting mixed cells

In this full nonnegative sum take j=0. The true side Gauss conditions now force k_x=A, k_y=B; the shared side tag is the unique (A,B,C) invariant. Each of the sixteen cells with neither x nor y is vacuum v0. The four cells with only x and two cells with only y are genuine high triangles U_A and U_B respectively, with their ordinary vacuum factors. At either of the TWO actual cells containing both x and y, with the remaining vertex radial zero, the two trivalent junctions are the output cap and the side on the actual common edge xy. The two other active sides are bivalent paths of spins A and B. The direct edge between the trivalent junctions has spin C, and the third path is vacuum. This is precisely the true positive theta Gram Q(A,B,0;C), not a product of independent Wilson triangles. All spin orientations in this lower term may be taken in the positive Gram convention; the overall reflected product of magnitudes is independent of the harmless external unit phases.

Therefore, with ordinary normalized exterior half-faces explicitly restored,
    |<m(A,B,C),T_0 0>| >=
      (d_A^5 d_B^3 d_C)^(1/2) d_A d_B
          v0^16 U_A^4 U_B^2 Q(A,B,0;C)^2 .                    (1)
This is an actual lower because EVERY radial term of the original coefficient is nonnegative by the above symmetry, not because an unproved signed high-spin remainder was discarded. The direct label C is a real interacting shared face; it is free in the ordinary physical fusion interval, not set equal to one of its neighbors by hand.

## 3. Unequal-scale strict trivalent-plus-vacuum Gram

We need a quantitative result beyond the previous comparable-spin strict triangle bound. Use A>=2B, |C-A|<=B/2, with B sufficiently large and integer labels. Both large labels A,C are comparable; the three actual triangle defects are at least cB. The genuine normalized trivalent B3 formula of trivalent-exact-gamma.md, with its exact positive gamma-product and uniform Stirling bounds, gives
    B3(A,B,C) >= c_gamma A^-1 B^-1/2 .
Indeed the three numerator lengths yield A sqrt(B), the denominator semiperimeter and its defects yield A^2 B; all relevant quantities remain uniformly in these ranges. This estimate is uniform even if B/A tends to zero, as long as B grows.

Let F(r) be the actual common-axis trivalent minimal-K magnetic diagonal coefficient averaged with the squared normalized invariant components. Those components vanish unless m_A+m_B+m_C=0, and their one-leg marginal on spin A is exactly uniform 1/d_A by SU2 invariance. Strict triangle margins imply at least one polar deficit j_i-|m_i|>=cB: otherwise the three signed extremes would have sum less than the true minimum signed-spin gap. The actual polar transfer estimate bounds each magnetic coefficient by two powers of q(r)=(2cosh(r/2)-1)^-1. On EVERY contributing tuple, split the combined halfsum of its deficits between the guaranteed cB and the deficit of the A leg. Averaging with its genuine uniform marginal gives
    |F(r)| <= C q(r)^(cB/2) (1/d_A)
                           sum_(m=-A)^A q(r)^((A-|m|)/2).
For 0<r<=1 the geometric series is bounded by C min(d_A,r^-2), and q(r)<=exp(-c r^2). Hence
    |F(r)| <= C exp(-c B r^2) min(1, 1/(A r^2)).               (2)
For r>=1 use q(r)<=exp(-c r), the marginal sum O(1), and B sufficiently large; the resulting far-radial integral is O(A^-1 exp(-cB)) in the actual curvature−1 H3 volume. These estimates use high-spin Cartan coefficients before any summation over the actual magnetic tuple, not a Gaussian scalar ansatz for the unequal invariant.

The genuine four-leg minimal Gram G=B4(A,B,C,0) inserts phi(r) into the same exact B3 radial integral. With |phi(r)-1|<=Cr^2 at r<=1, (2) yields
    |B4-B3| <= C integral_0^1 r^4 exp(-c B r^2)
                                  min(1,1/(A r^2))dr
                   + C A^-1 exp(-cB)
              <= C A^-1 B^-3/2 .
This gains the needed additional A^-1 in the noncomparably large ratio, which the earlier comparable-cone error estimate alone would miss. Thus for all sufficiently large B, uniformly as A/B grows without bound,
    B4(A,B,C,0) >= c_gamma A^-1 B^-1/2 .

Use the proven WHOLE physical theta comparison of whole-theta-shape-gram-floor.md:
    Q >= c_gamma [max d_lateral/(product d_lateral)^(3/2)] G^dagger G .
In this actual mixed cell lateral spins are A,B,0, direct C. The bracket factor is comparable to A^-1/2 B^-3/2. Consequently
    Q(A,B,0;C) >= c_gamma A^-5/2 B^-5/2 .                     (3)
This is a lower on the complete positive noncompact mixed theta Gram, not a large-Immirzi estimate at fixed labels or a restricted boost saddle.

Combine (1), (3) and the actual sharp vacuum triangle lower U_s>=c d_s^-5/2. The exterior factor is comparable to A^3 B^(3/2), radial k_x,k_y weights to A B; the local factors give A^-10 B^-5 A^-5 B^-5. We obtain the announced ordinary full amplitude lower
    |<m(A,B,C),T_0 0>| >= c_gamma A^-11 B^-15/2 .
This explicitly allows an independent middle scale and a whole growing interval of physical shared-face colors C. No upper bound or sharp three-parameter amplitude law is asserted.

## 4. A joint physical multi-color outgoing tail lower

Normalize the complete outgoing vector Psi=T_0|0>/||T_0|0>|| as before. The physical states m(A,B,C) with distinct triples are orthogonal: they give different ordinary slice edge labels, each with its unique actual tags. For large K>=4L, L sufficiently large, choose integer A in [K,2K], B in [L,2L], and C in [A-B/2,A+B/2]. There are comparable to K L^2 distinct such triples, each with squared normalized coefficient >=c K^-22 L^-15. Hence the actual unconditioned probability of this specified adjacent-output family in these ranges is at least
    c_gamma K^-21 L^-13 .
The cut area includes the two true seam edges incident to x, each of color A, while the three exclusive output edges around y (excluding the shared xy) carry B. Thus this is also a legitimate joint lower event for two distinct observable sets, large seam area and large exclusive rank-two-neighbor colors. It is NOT a claim that the TOTAL area at y scales as B independently, since the shared xy color C is itself large. Nor is it a statement of statistical independence; it is a joint lower with the actual shared face and mixed theta interaction included.

This gives real multi-color noncanceling outgoing channels involving adjacent excitations, in contrast to a simple product of independent Wilson loops. It is compatible with the previously proved seam moment upper exponent 58/3 and the known Wilson single-loop lower exponent 21: we have not lowered that tail exponent or proved the exact seam threshold. Its new content is the physical reflection sufficient condition on the full radial sum, the unequal-scale Gram floor and the genuinely coupled multi-color joint observable weight in the source-free unmeasured theory.

Verification: AdjacentMulticolorVacuum.lean checks the actual adjacency, connected remaining vertex graph, rank-preserving fixed-point-free coordinate reflection, incidence census and exact triangle/exponent arithmetic. adjacent-multicolor-vacuum-replay.py independently verifies the exact graph and spin routes, including the 16 real vacuum, six simple triangle and two mixed theta graphs in the lower term. The unequal-scale polar/Gram proof and true magnetic orientation/complete radial pairing are analytic, not a claim of overall Lorentz kernel formalization.
