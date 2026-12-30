[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Stronger genuine full-radial norm upper from the bivalent source: the matched-side shape contractions split into physical pairs

For the same original growing matched h and bivalent input u₀, take ANY fixed outgoing spin colouring m with all its 36 dimensions in [cJ,CJ] (including the uniform all-middle-star 36/36 metric families). Retain all actual exterior invariant shape spaces, arbitrary entanglement, every radial spin and all noncompact integrals. The complete operator-vector bound is

    ||P_m T_h u₀|| ≤ C J^(-42) polylog(J).                         (1)

Consequently the whole macro exterior rectangle norm is ≤C J^(-24) polylog(J); the genuine 1-parameter uniform star family over b∼J has norm ≤C J^(-83/2) polylog(J). The earlier rectangle bound J^(-45/2) was weaker. These are finite one-band absolute norm bounds, uniform real Immirzi, not just an estimate on the positive selected shared Kraus. They do not imply norm leakage vanishes after the still-unknown normalization ρ_h (the bivalent lower alone is too small for this). They complement the rigorous positive colour and regular-metric lower results.

## 1. Only two free local tag indices, and an actual whole-pair norm gain

At each of the 24 actual flags (x,i,z), input cap A is bivalent, output B carries all four labels, matched side C is the only potentially nontrivial sewn shape index, and nonmatched sides D,E each have exactly one zero input leg and three physical spins. They therefore have either NO singlet (whole radial history absent) or their single normalized trivalent tag. This applies to ALL admissible radial label lists, not only the uniform-star witness. Use logarithm base 2 dimensions H=log J and p,t,q for radials at x,i,z. On the actual K5, edges AB,AC,BC,BD,BE all have log H+O(1), AD=AE=0, CD=p, CE=q, DE=t; the bounded errors are uniform in the actual macro label boxes. The only free local tensor is H_cell:C→B. At fixed global radial labels, the 36 physical side identities therefore split the actual tensor network into 12 disjoint matched-edge pairs. The entire outgoing tag vector is a product of fully sewn matrices H₁ H₂^T (with the unitary dual on the actual shared tag basis). No other shape index is contracted across those pairs. For either sewing

    ||H₁ U H₂^T||_HS ≤ min(||H₁||op||H₂||HS, ||H₁||HS||H₂||op)
       ≤ (||H₁||op||H₁||HS ||H₂||op||H₂||HS)^(1/2).

Thus we can use half the sum of a local op exponent and a local HS exponent uniformly over all 24 cells, not the earlier arbitrary three-side orientation average. This is the source of the improvement, and retains the whole matched-side identity.

Apply the previously proved integrated 2-tag versus 3-tag K5 flattening and root irrep-row gain of full-macro-area-window-operator-bound.md / matched-bivalent-macro-coupling-bound.md. Root at A. For the Hilbert-Schmidt vector of H take the two tag indices B,C on the two-tag side, with D,E paired on the other side and the fixed root A. Opposite matching BC and DE among the actual complementary four sites gives gain

    G_HS≥2H+(p+q+2t)/2.

(The six edges contribute 3H+p+q+t, matching edges add H+t; root unequal-pair bonus not needed.) For its operator norm instead put B,D on the two-tag side, with D fixed, and A,C,E on the other side with A,E fixed. Choose genuine complementary matching BD and CE. It contributes (4H+p+2q+t)/2, PLUS root unequal-pair bonus H/2 (A-B is macro and A-D vacuum; A-C macro and A-E vacuum). Interchanging D and E supplies the other maximum. Hence

    G_op≥(5H+p+q+t+max(p,q))/2.

These are actual flattening bounds with the trivalent side tags fixed in their unique unit state; no multiplicity estimate is inserted. The paired mean gain G=(G_HS+G_op)/2 is

    24G=54H+12(p+q)+18t+6max(p,q).                             (2)

## 2. Genuine radial label counting before the signed spin sum

The entire nonmatched primal vertex graph is the actual connected bipartite graph between rank-two and outer rank-one/rank-three vertices. Each of its edges imposes the true triangle | r_v−r_i |≤n_e≤r_v+r_i with n_e∼J. First suppose ALL radials are O(J), in a fixed large multiple of J. For clarity choose a small fixed c₀>0 such that two radial dimensions below c₀J cannot share a nonmatched edge by the triangle lower. Call those vertices low; all others have log radial H+O(1), and each low vertex has only high neighbors. Enumerate the true low radial labels first in their dyadic shells. For each high vertex with a low neighbor, its radial label is restricted to an interval centered at the actual fixed outgoing spin on that edge, of width at most twice the chosen low radial. Choose its smallest shell-log low neighbor (if any), bounding its count by that width. High vertices without low neighbors cost at most O(J). All these are upper counts: additional consistency conditions on a high spin shared by different triangles or on matched sides can only reduce them. No assumption that the actual high spin equals the same outgoing spin on different edges is made.

Clipping log radial values at H changes them by only O(1) in this moderate region. The individual count exponent at any vertex can now be taken as min(its own log, all nonmatched neighboring logs, H), up to bounded errors. At a rank-one or rank-three vertex its incidence degree is six, at rank-two degree four. Allocate the face weight and the smaller conditional count upper onto its actual incident cells: an outer vertex x can use min(p,t)/6 in any cell touching the real neighboring middle i; for the middle vertex i use min(p,t,q)/4 for a cell with its two actual outer neighbors. This is an upper since the global minimum log is no larger than any of these local choices. In addition pay exactly p/6+t/4+q/6 for the radial face weights, and H per cell for the fixed exterior weights. The resulting local cost is

    24 C =24H+4(p+q)+6t+4min(p,t)+4min(q,t)+6min(p,q,t).         (3)

No radial shell spin-count over the entire macro scale is charged twice to the same true label. The bounded log errors from the low/high threshold affect only a fixed prefactor.

In this moderate region the actual triangle hierarchy on both nonmatched sides gives two alternatives: if t is below H beyond a fixed bounded gap, then p=q=H+O(1); otherwise t=H+O(1), with 0≤p,q≤H+O(1). Evaluating the piecewise-linear expressions exactly in the ideal representatives (their O(1) perturbations again cost a constant), equations (2)−(3) give

    t≤H,p=q=H:   24(G−C)=52H−2t≥50H;
    t=H,p,q≤H:   24(G−C)=42H+4(p+q)+6(max(p,q)−min(p,q))≥42H.

Thus the total of 24 local gains over costs is at least 42H+O(1). There are only polynomially many dyadic label shells in log J in this region; the fixed logarithmic factors of the true integrated K5 norm are absorbed by polylog J.

We also keep ALL radials outside this bounded region. If any radial is larger than a sufficiently large fixed multiple of J, every radial along a true nonmatched path differs from it by at most the sum of the outgoing spins on that path. The connected real graph has bounded diameter, so all 14 radials are then comparable to the same largest dimension D; let R=log D. Thus p=t=q=R+O(1) on every real flag. Even independent spin counts (including dimensions) are sufficient here: independent local cost is H+(p+q)/3+t/2, and (2) gives

    24(G−C_independent)=50H+20(R−H).

The resulting complete tail dyadic sum converges geometrically, at least as strongly as claimed in (1), including any powers of the largest log D. In particular no physical radial of order much larger than the macro exterior has been discarded. All noncompact integrations are included in the already established integrated local estimates. For each fixed radial configuration sum the actual finite shape identities first, then use the triangle inequality for norms of the resulting output vectors before summing the radial labels. This is legitimate Minkowski, not a signed-weight probability model. It proves (1) for the actual entire fixed-output shape block. Finally the true orthogonality of different complete external spin colours bounds the norm on an arbitrary macro output rectangle containing O(J^36) such labels by J^18 times the right hand side of (1), or by J^(1/2) for the uniform one-parameter family. Self-adjointness gives the corresponding reversed norm. No projections on intermediate slices of relation T^k have been introduced.

Verification: BivalentMacroMatchedPairNorm.lean proves the actual local geometric-mean exponent arithmetic, both moderate cases, high-hierarchy gain and true low-neighbor interval inequality. Graph pairing and connected degree counts follow from the already checked 24 flags, 12 matched edges, and 24 nonmatched edges, and are independently replayed by the companion. The integrated all-tag estimate, Hilbert product bound and exact spin counting are the analytical parts given above. This does not infer principal spectrum weight from a local positive term or claim geometric calibration of full ρ_h.
