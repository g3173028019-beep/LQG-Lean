[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact embedding-sign metric for homogeneous Gauss nodes

Set q_abc=J_a·(J_b×J_c) for distinct edges and extend it antisymmetrically,
by zero on repeated labels. Q_w=Σ_{a<b<c}w_abc q_abc for any real
alternating weights w. The unnormalized AL signed seed is w=sgn of the
tangent determinant. Absolute value, square root and overall volume
units are separate. There are N≥4 distinct labels.

## Ward identity and an open sign cell, unequal spins allowed

On an arbitrary magnetic singlet Σ_d q_abd=0 for a≠b. This is not a
classical commuting manipulation: before restricting to distinct d,
the two repeated terms are −iJ_a·J_b and +iJ_a·J_b, cancelling *only
together*. The remaining sum is (J_a×J_b)·J_total, which kills the
singlet. OrientedFluxContractions.contacts/ground and
CyclicTangentWard.vanish_row (662bf132) verify this pointwise with
general heterogeneous edge bundles. Summing the rows over a<b counts
each sorted triple with signs +,−,+. It follows that the all-positive
chirotope has Q=0 on the **whole** Gauss subspace at any valence.
This need not be a coplanar or tangent-degenerate embedding:
v(t)=(1,t,t²), t₁<…<t_N, has determinants
(t_j−t_i)(t_k−t_i)(t_k−t_j)>0. Strict positivity persists in an open
neighborhood of every such finite set. CyclicTangentVolume.moment_flower
(4c1e6a0a) verifies the actual sign-weighted result, including arbitrary
spins. A different ray arrangement at the same labels gives the
nonzero block in eight-face-volume-obstruction.md.

More generally only the class of w modulo (dp)_abc=p_ab−p_ac+p_bc
is observable, since Σ_(a<b<c)(dp)_abc q_abc equals Σ_(a<b)p_abΣ_c q_abc.
WeightedTripleIncidence.ward directly verifies the counting for arbitrary
weights, not only signs. In particular choose some fixed last edge d
and subtract p_ab=w_abd; the remaining interior coefficients are the
four-edge circuits
 σ^w_abcd=w_abc−w_abd+w_acd−w_bcd.
The special all-positive weights have σ=0. Brunnemann–Rideout
[0706.0469](https://arxiv.org/abs/0706.0469) already established
embedding-sensitive higher-valence spectra; no new-physics priority claim.

## Exact Hilbert–Schmidt response for equal spins

Now suppose *all* edges have the same spin j>0 and N·2j is even; the
Gauss space is nonempty. For arbitrary real alternating weight tables
w,z one has on this physical space the ordinary unnormalized matrix trace

 (N−3) Tr(Q_w Q_z) = Tr(q_123²) Σ_{a<b<c<d} σ^w_abcd σ^z_abcd.

This calculation concerns true signed flux triples, not a classical
Gram matrix. The normalized trace works identically on both sides.
It does NOT identify the smallest volume eigenvalue or the full spectrum.

1. The independent permutation unitaries of equal tensor factors
   preserve the Gauss space and carry actual ordered flux insertions
   to the relabelled operators. Thus Tr(q_I²)=A for each distinct
   ordered I. For two triples sharing zero or only one edge, exchange
   the two labels particular to I: the trace is its own negative,
   hence zero. For two triples sharing a consistently oriented pair
   write B=Tr(q_abc q_abd), c≠d. Permutations imply a single B.
2. The exact magnetic Ward row, traced against q_abc, says
   A+(N−3)B=0. Inconsistent orientations reverse the sign by the
   parity of the permutation required to align the shared pair.
3. For fixed a<b<c this gives
   (N−3)Tr(q_abc Q_w)=A Σ_d σ^w_abcd, extending antisymmetrically to
   all orders. The terms with d=a,b,c vanish. For each other d the
   contributions are w_abc−w_abd+w_acd−w_bcd: each different triple
   sharing two labels occurs exactly once, and w_abc occurs N−3 times.
4. Multiply by z_abc and sum on sorted triples. Each sorted tetra of
   indices contributes
   (z_abc−z_abd+z_acd−z_bcd)σ^w_abcd, with no 3! or 4! factor.
   OrderedCircuitEnergy.energy verifies this combinatorial contraction
   for all alternating three-forms, arbitrary lists and coefficient rings.
5. A>0 for **every** allowed N,j, including N=5 (where a lone
   spectator cannot be a singlet). Prepare the physical product
   |singlet_12>⊗|singlet_(3…N)>. The latter exists: couple the remainder
   in pairs, or for an odd remainder use a triple of integer spins
   j,j,j coupled to zero and pair the rest. On this state
   q_123 ψ=−i (J_1·J_3) ψ. Each one-leg reduced density is maximally
   mixed by SU(2)-invariance and irreducibility. The two blocks are
   independent, so ||q_123 ψ||²=[j(j+1)]²/3>0.
   Consequently the homogeneous AL signed operator vanishes on the
   entire physical Gauss space **iff every four-edge circuit is zero**.
   The independent operator space spanned by q_abc has real dimension
   binom(N−1,3): fix one last edge and solve the Ward relations; the
   resulting circuit norm is positive definite on the remaining
   coefficients. This is an operator-span rank, not the dimension
   of the Gauss Hilbert space or the rank of a particular Q_w.

Status: magnetic Ward cancellation, physical all-positive sign cell
and arbitrary fourth-degree incidence energy are verified in stock Lean.
The representation/traced-row and positive-state assembly in steps 1–5
is presented analytically; do not label the general Hilbert–Schmidt
formula a fully native magnetic Hilbert proof without an explicit
adapter. The eight-edge fixed-volume example is independent of the
equal-spin trace identity.

## Physical embedding criterion in ordinary projective geometry

Assume a finite arrangement of outgoing rays with no coplanar triple (N≥4). For each subset of four, its one linear dependence is given by the vector of signed 3×3 cofactors. Multiplying *all* coefficients by −1 is immaterial. If the dependence has a 4:0, 3:1, or 2:2 sign split, the squared circuit σ² is, respectively, 16, 4, or 0. These are exhaustive because all cofactors are nonzero. In the first case the four rays positively enclose the origin; in the second one lies in the positive cone of the other three; in the third the positive cones of two pairs meet. Hence the equal-spin trace response literally counts 16 times the first subsets plus 4 times the second, independent of ray labels and positive rescaling. For spin half multiply the count by 3(N+2)/(32(N−1)(N−3)) to obtain τQ².

More strongly, on ANY homogeneous spin Gauss space with nonzero multiplicity and j>0 the *entire AL operator vanishes* exactly when the rays can be projected from the origin onto an affine plane in an open hemisphere, where they become the vertices of a strictly convex polygon. Proof: the physical trace metric says all σ must vanish; all four circuits therefore split 2:2. If the origin belongs to the convex hull, ordinary R³ Carathéodory gives a positive dependence on at most four rays; the rank-three genericity rules out ≤3 and a positive circuit contradicts 2:2. Thus an open separating hemisphere exists. After positive radial projection to a plane, dependence signs are unchanged and their coefficient sum is zero. A planar 3:1 circuit is precisely a point inside the triangle of the others. If a projected point were not extreme, planar Carathéodory places it in some such triangle, contrary to 2:2. Conversely every four vertices of a strictly convex polygon are in convex position: the two diagonals meet, giving a 2:2 circuit. This converse is actually sufficient for arbitrary spin assignments by Gauss; for the converse necessity we retain equal nonzero spins. Covers arbitrary ordering and all generic finite arrangements, not only the positive moment-curve example. With point collinearities/antipodalities/zero cofactors do not apply this equivalence.

In the hemisphere case every convex projected four-subset has one crossing of disjoint straight segments, while a triangle with an interior point has none. Therefore the measured squared volume is proportional to the shortage of crossings from binom(N,4) of the straight projected complete graph. This is an actual scalar readout, not a reconstruction of all directions.

**The scalar count is not spectral completeness, even inside one hemisphere with all triples independent.** Take six spin halves, rays (x,y,1). First five planar points are (0,0),(9,0),(8,9),(−1,7),(2,2). The last point is (1,3) in embedding A and (1,6) in B. Among all twenty triangle determinants none vanishes in either case. Both squared circuit sums are 24, hence the same physical Tr Q²=6 on the five-dimensional exact magnetic Gauss space, but direct action on all five Gauss basis waves gives Tr Q⁴=10 and 18 respectively. Because Q is i times a real skew-adjoint operator in its physical Gram metric, its signed spectra are {0,±1,±√2} and {0,0,0,±√3}. The entire zero-volume degeneracy therefore increases 1→3 upon moving one tangent while the Frobenius size and RS volume do not change. Compute the positive values V_AL by √(κ³|Q|/8), not by using Q as the volume itself. The five magnetic waves are a mathematically complete kernel basis, not a variational ansatz (CubicHalfGauss.completeness_entry).
