[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical spin and shape sieve across every rapidity, including ideal normals

For the actual tilted-cap EPRL bands, define E from the previously specified SU(2) matching using the **sampled** exterior spins. All assertions concern the fixed finite k, fixed gamma, fixed prepared exterior with sufficiently small true six-edge strain (zero allowed), normalized interior spin variables divided by J. They do not exchange limits with k or with an expanding exterior. There is no claim that a candidate surviving this sieve supplies a nonzero real or complex saddle.

* For k=2 (the real 48-cell band), the ENTIRE low-excess contribution E≤δJ is poly(J) exp(−cJ) for some fixed δ,c>0. No restriction is placed on how the 14 longitudinal labels are distributed between the two bands or on the noncompact group variables.
* For k=3 (the real 72-cell band), each of the two columns t=(1,5,7) and t'=(14,10,8) must pass through completely collinear four-face intertwiners at BOTH internal slices in any compactified zero-defect limit E/J→0. Equivalently the integrated contribution separated by a fixed tolerance from this candidate set is exponentially small, with δ chosen sufficiently small for that tolerance.
* There are at most NINE candidate leading distributions of the three longitudinal spins among the three slabs for each flagged triple (at most 81 joint choices before other tests). They are given explicitly below, not fitted. Outside any fixed neighborhood of these distributions the true all-group-uncut, all-other-label-unrestricted low-excess contribution is exponentially suppressed. This is stronger than merely demanding two active slabs. It is not a lower bound inside the remaining neighborhoods.

## 1. Actual side closure, ideal wedges, and the signed regular transport

Orient the first triple from cap P=0 to Q=15 and the other in reverse. The three cap edge-face spins a_i and their successors a'_i satisfy at zero normalized excess
     
    a'_(xy)=a_(xy)+r_x+r_y

by saturation of EACH of the three positive half-weight matching edges. All a_i stay bounded away from zero. The equatorial triangle h is the same on every layer. At each of the side nodes C_i its old and new coherent directions are antiparallel by the true SU(2) Gauss test. Every positive radial face there has the **old** direction in forward time, or the **opposite** of the starting direction when traversing these equations backwards. That common reversal will not affect equality tests.

Use the compactified true wedge tests of ideal-side-normals-and-one-slab-exclusion.md. Fix a regular starting slice node A: the projections of its three other unit area directions onto the two-plane orthogonal (in its rest space) to n_h are nonzero and pairwise nonparallel. Both external measured tetrahedra satisfy this. The standard dual convention is important for signed, not merely projective, transmission. If d_XY denotes the rest-frame unit tangent from normal X towards Y along their hyperbolic geodesic, at positive or infinite limiting separation a matched link has n_X=s d_XY, n_Y=s d_YX with the SAME s. In a Cartan pair the two tangents point in opposite transported directions and the coherent contraction dualizes one endpoint; this is also the equal-magnetic-index condition in the true diagonal booster. At zero separation one has ordinary opposite normal matching. An overall dualization of a sewn node reverses all its rays together, not individual c_i=n_i·n_h.

Anchor N_A in H³. If the neighboring slice N_B escapes to ideal K_h, every side N_Ci must escape towards K_i different from K_h. Otherwise, as shown by the shared face/null plane tests, n_i^A would be parallel to n_h^A. All four directions as seen by B are then collinear. The three K_i are pairwise distinct because their projections along the transverse plane have distinct unoriented lines at A. From C_i the directions to A, B and every other C_j all coalesce. At B the signs of its three rays relative to the common h line therefore split in the same groups as the three s_i at A (a common overall sign is immaterial).

If N_B stays finite, its h face and A's h face span the same spacelike two-plane P. A bounded side node transmits the full old face plane to the new one. An escaping C_i instead singles out a shared null normal K_i to those planes, never a transverse-zero or axial ray. The projected transverse lines at A and B thus agree. In particular B inherits regularity. If A and B are distinct (r=d(A,B)>0), all C_i must escape: two bounded endpoint normals orthogonal to both the common h face plane and a distinct nonparallel common i-face plane cannot be different future unit timelike vectors. The projected positive Gauss equilibrium fixes the three absolute magnitudes up to a common factor. Write

    c_i=n_i·n_h, u_i=artanh(c_i),
    a_i=ρ L_i cosh u_i, b_i=a_i c_i=ρ L_i sinh u_i, Σ b_i=−h.

The L_i>0 can be chosen unchanged in the two frames. They are the relative magnitudes of three noncollinear transverse vectors with zero sum. In particular L_l<L_i+L_j for EVERY permutation. In the case r=0, bounded C_i transfer opposite intrinsic n_i; escaping C_i give the same conclusion using s'_i=−s_i at their two ends and coincident cap normal. Since the h arrows reverse as well, the signed c_i remain unchanged and closure fixes ρ'=ρ (h>0). Such a step has no leading spin increment.

For finite r>0 set n_h^A=ε d_AB, n_h^B=ε d_BA. Write the ideal ray on side i as K_i proportional to both N_A+s_i n_i^A and N_B−s_i n_i^B: the directions toward A and B coalesce as seen by this C_i, but its old/new area directions are opposite. In the spatial axis along d_AB the signed polar rapidity of K_i is ε s_i u_i at A and ε s_i u_i' at B after transport of that axis. Hyperbolic aberration subtracts r, hence

    u_i'=u_i+s_i ν,       ν=−εr.

If the radial face connecting C_i and C_j carries positive spin then s_i=s_j. Indeed both side directions toward the other node are collinear with their directions toward A, because the two ideal K_i,K_j differ. Saturation at BOTH side nodes assigns their outgoing radial rays the respective old rays (or simultaneously the opposite for backwards traversal); the matched radial link requires the endpoint pole signs to coincide.

Suppose the signs split. Write i,j for the two plus signs and l for the lone minus sign, absorbing a common reversal into ν. Both radial spins incident on face l would connect opposite-sign side normals; they must vanish. Thus a_l'=a_l. Set S_s=a_i+a_j−a_l. Summing the shifted b_i' gives ρ'/ρ=h/(h cosh ν−S_s sinh ν). Clearing this positive denominator D gives

    D(a'_m−a_m)=(S_s a_m+h s_m b_m)sinh ν .

A fixed minority face requires S_s=h c_l, and using Σ b=−h gives
     
    a_l²−b_l²=a_i a_l+b_i b_l+a_j a_l+b_j b_l,
    L_l=L_i cosh(u_i+u_l)+L_j cosh(u_j+u_l)≥L_i+L_j.

This violates the strict transverse triangle inequality. Consequently every regular step changes all three signed polar rapidities by ONE common amount, including zero. The three corresponding face-area increments are proportional to S a_i+h b_i where S=Σ a_i. The line of possible increments is determined from EITHER endpoint, by the same backwards calculation.

If every internal slice avoided a collinear reset, induction from P would force the final differences of the three u_i to be the same. The measured endpoint magnitudes themselves preclude this: the first i requires cosh² of that common change >3 for both choices of the sign of each endpoint |c_i|, while the second i requires <2, as checked in ideal-column-polar-guards.py. Thus there must be a collinear internal slice. Here noncollinear but partly irregular new slices have not been tacitly discarded: any step out of a regular slice either inherits all three regular projected lines or makes all four rays collinear.

## 2. A singular step uses just one actual vertex budget

At a collinear node B adjacent to regular A the signs discussed above are not all equal: closure would then give Σ a'_i=h. On these two triples Σ a_i>h throughout by the strict measured initial inequality and nonnegative monotone increments. Since any strictly positive r_x connects two equal s_i, only the vertex common to the two same-sign edges can move. Write

    S_x=a_(xy)+a_(xz)−a_(yz),       ΔS_x=2r_x.

The interval calculation establishes 0<S_x(P)<h<S_x(Q) for all three x independently. Hence the only possible signed-collinear closure on a slice in this box is S_x=h for some x: all S_x stay positive, and Σ a_i>h. Its signed face pattern isolates the opposite face yz. A transition between a regular and such a singular slice can therefore support r only at a vertex x with S_x=h at the singular end. This reasoning applies from either direction. All three total budgets R_x=(S_x(Q)−S_x(P))/2 are strictly positive.

At k=2 a collinear internal slice has regular external neighbors on BOTH sides. Each step can feed only one vertex, so the three positive R_x cannot be attained. Combined with the no-reset obstruction, this excludes every threshold configuration.

At k=3 suppose exactly one internal slice were collinear. The other is regular by propagating from its neighboring measured external cap. The collinear slice itself is adjacent to at least one measured cap. On that external step only x moves, so **only** S_x=h there: the other two charges stay strictly below h if measured from P, strictly above h if measured from Q. The second singular step adjacent to that same slice can therefore feed only the SAME x. All R_y,R_z for the two other vertices must be provided by one regular-to-regular step at the opposite external cap. Its measured radial slope vector is, up to a common scalar,

    V_x=[(h b_xy+S a_xy)+(h b_xz+S a_xz)−(h b_yz+S a_yz)]/2.

The three R_x/V_x are strictly pairwise different at BOTH prepared endpoints; all V_x>0. At P they are approximately 5.75927, 5.09868, 2.63061 and at Q 0.606057, 0.108552, 0.364538. ideal-reset-charges-exact.py computes disjoint outward rational intervals from the cap length Gram, using h b_xy=−[L_xy² g_x(z,P)−g_x(y,z)g_x(y,P)]/4, not a fit to booster samples. Therefore that remaining single regular step cannot supply the two prescribed totals either. Both internal slices must be collinear.

## 3. Actual remaining double-reset distributions and scope

Define p_x=(h−S_x(P))/2>0, q_x=(S_x(Q)−h)/2>0, so R_x=p_x+q_x. At both ends the unknown column has to jump directly between a regular and collinear slice. For some choice x,z in the triple, its three leading radial vectors in temporal order can ONLY be

    p_x e_x ;    R−p_x e_x−q_z e_z ;    q_z e_z.

The reference lower vectors p are approximately (0.147486,0.010254,0.139644), and q are (0.159828,0.0199855,0.00320234), in order (1,5,7) with complementary ordering (14,10,8) and reversed time. They describe actual individual longitudinal face spins, not cap-intertwiner eigenvalues. A finite O(1) spin or a sublinear radial budget disappears in these leading variables; it has not been set to zero in the original amplitude. Strained values are defined by the same cap expressions. The ratio gaps, charge separations and measured end regularity persist for a small true exterior strain.

As in the preceding uncut packet, the argument is a compactification contradiction for attempted sequences satisfying all macroscopic wedge, sign and closure tests with tolerances tending to zero. All spin ratios here lie in a compact set by Gauss and the cost window. For each separated closed complement of the candidates there is a fixed positive angular/closure defect once the relative excess and the prepared exterior sampling neighborhood are sufficiently small. Use the physical magnetic-pole bound (with the compact-projective test near zero rapidity) or the projected coherent norm to obtain exp(−cJ). Retain a fraction of the spherical K5 integrable envelope even on a defective wedge; the remaining tetra and label counts are polynomial, as detailed in ideal-side-normals-and-one-slab-exclusion.md. A Gaussian exterior tail outside the chosen fixed neighborhood is exponentially small. Bounds apply to the restricted absolute estimates on these parts, not to a normalized probability or a numerator/denominator ratio.

CollinearResetSieve.lean checks finite charge, slope, split-sign algebra, two-layer combinatorics and nonproportionality implication; the rational replay handles cap geometry. The noncompact EPRL exclusion is a separate analytic proof candidate. In particular even the nine patterns need not contain a contributing sector, and no polynomial lower is established for this actual curved preparation.
