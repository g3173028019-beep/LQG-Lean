[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual paired nondegenerate tetrahedra with exact intrinsic triangle matching in the unmeasured EPRL transfer

This builds on the original 24-cell pointwise-mirror curved-h family and the two actual activated extreme stars, not a new amplitude. The earlier nondegenerate-theta-shape-route proves nonzero local regular volume and genuine near-LS shape effects with arbitrary unknown unitary transport between the two actual cells. Here we use the **specific role-preserving shared side (1,13)** in the actual double-extreme geometry to obtain a stricter, direct metric-matching result: prescribed genuinely closed nondegenerate coherent tetrahedra on the two adjacent outgoing cells can have exactly the same three shared triangle edge lengths while their true complete transfer coefficient from the bivalent source is bounded below polynomially. This works on both complementary halves. Other cells still include degenerate colors, and this does not prove the full macro Regge geometry or the free global principal spectrum.

## 1. Exact shared-side role transport

Keep the same integer spin data h, the fixed curved family n=(2,-2,5,3), and the actual distinct macro ranges J/128 <= B <= J/96 and J/64 <= C <= J/48 from double-extreme-star-coherence.md. The two double-extreme 4-simplices of R are exactly

    {P,Q,1,5,13}, {P,Q,1,9,13}.

P,Q denote the actual two temporal cap vertices; use P as the output apex (interchanging the names of P,Q does not alter the following). In either cell with middle vertex m=5 or 9, the outgoing B_cap tetrahedron is {P,1,m,13}, the incoming A_cap is {Q,1,m,13}, and C_side is the true side {P,Q,1,13}. The other two side tetrahedra D,E contain respectively 1,m and m,13. For the outgoing B_cap and matched C_side there is a canonical vertex bijection

    b_m : {P,1,m,13} -> {P,1,Q,13},
    P -> P, 1 -> 1, m -> Q, 13 -> 13.

It fixes the common physical triangle {P,1,13} vertexwise. In the actual face-role order A_cap, C_side, D, E on B_cap, this sends the four distinct triangles to the respective A_cap, B_cap, D, E on C_side. Their spin labels are a,a,B,C as in the actual wedge ledger:
    AB=a, AC=a, BC=a, BD=CD=B, BE=CE=C,
    AD=AE=DE=0.
Here the two a labels remain distinct **face roles**, so no apparently harmless swap of the two equal-spin slots is made. The mapping for m=5 followed by the inverse mapping for m=9 is the cap-to-cap map fixing P,1,13 and sending 5 to 9. The attached replay checks all face intersections and the labeled map for both actual cells and the two actual k transported partners. The side is an actual physical common side; no artificial link is inserted.

In the role order just defined, both local integrated theta operators are the SAME full operator Q(a,B,C;a). This is a relabeling of the exact positive theta integral of whole-theta-shape-gram-floor.md: the three middle points may be gauge-rooted in the same A,D,E roles, their entire mutual vacuum factors are retained, and the actual direct BC carrier is untouched. The two cells have identical labels and roles, not merely equal unordered spin sets. Vertex orientation or magnetic cup conventions are implemented by the canonical invariant dual and the transported tensor-slot bases; the whole local scalar phase is irrelevant to the squared outgoing coefficient. In particular the Hermitian identification here is not the assumption that an arbitrary slot transport between arbitrary neighboring tetrahedra is the identity.

For clarity the invariant dual on each compact leg of spin j is the antiunitary Theta_j taking |j,m_z> to (-1)^(j-m_z)|j,-m_z> with conjugation of coefficients. It equals the fixed rotation by pi about the y axis followed by conjugation in the magnetic basis. On the tensor product invariant subspace the common rotation acts identically, so the total dual on the real recoupling basis is ordinary conjugation, independent of the intermediate coupling spin. The actual complete common-side invariant identity can thus be written as the sum of e_l tensor Theta e_l over an orthonormal invariant basis. All physical spins in the forced datum here are integer, so individual cup reversal signs (-1)^(2j) are 1. Changing a local basis transports both its identity and its coherent rays; no diagonal-in-shape assertion survives arbitrary untransported changes, and none is needed.

After transporting the two outgoing cap spaces by b_5,b_9 into the common role space, the actual full sewn shape vector is therefore the canonical vectorization of Q Q^dagger, with the second factor in the dual space. Equivalently it is

    sum_l (Q e_l) tensor Theta(Q e_l)

up to an overall unit-modulus convention. This follows by inserting the complete physical identity at precisely this single common side. The whole physical Q is real in the chosen compact recoupling conventions and Hermitian by its Gram formula; either real-matrix transpose or conjugate-Hilbert-space convention gives the same positive Q Q^dagger. The other eight single-extreme and two passive factors play no role in this shape pairing. The equality concerns the **forced complete shared r=0 datum** in the real noncancellation proof; it does not assert arbitrary shared r histories factor into this one simple pair.

For any unit complex invariant shape w in the common (a,a,B,C) tag space, the exact matched outgoing pair w tensor Theta w then has scalar pairing

    <w tensor Theta w, vec(Q Q^dagger)> = ||Q^dagger w||^2
          = <w,Q^2 w> >= c_gamma J^-13.

The local positive theta floor is uniform over the entire shape space, so this is true for every chosen ray w and in particular the closed regular coherent tetrahedron constructed below. This is stronger geometrically than a Frobenius lower on an unspecified entangled shape tensor; it sacrifices the sqrt(d) counting gain to specify **both** shapes in advance. The direction is complex, not an arbitrary real tag with no coherent classical interpretation.

## 2. Explicit real closed tetrahedral data and fixed matched triangle lengths

Work at the actual rounded integer spins a,B,C, and set L=C. Construct four outward face area vectors (the common physical Planck-area factor is irrelevant to shape)

    A1=(x,0,C/2), A2=(-x,0,C/2),
    A3=(0,y,z), A4=(0,-y,-C-z),
    x=sqrt(a^2-C^2/4),
    z=-B^2/(2C), y=sqrt(B^2-z^2).

These obey EXACT closure A1+A2+A3+A4=0 and norms (a,a,B,C), since 2 C z=-B^2. All quantities are real, x>0,y>0 because a>=J/5 and B<C<=J/48. More specifically x>=a/2, y>=B/2, so the absolute oriented triple determinant is

    |det(A1,A2,A3)| = x y C >= a B C/4 >= c_0 J^3 >0.

The four face vectors correspond to an actual nondegenerate Euclidean tetrahedron. This may be obtained directly rather than assuming a reconstruction theorem: for three adjacent outward face vectors F1,F2,F3 set the invertible matrix F with these columns, and choose the three associated edge vectors as columns of U=u F^(-T), u=-sqrt(2 |det F|). The outward face vector matrix at the three faces incident to the origin is -|det U| U^(-T)/2=F. Thus the cofactor identities give precisely those three outward face area vectors; the remaining opposite outward face is minus their sum. Equivalently the edge Gram matrix is 2|det F| (F^T F)^(-1), giving the same positive metric without an orientation choice. Its actual volume satisfies V^2=(2/9)|det F|. The spin ratio boxes are bounded away from zero and the determinant inequality is uniform, so all six edges are bounded above and below by positive constants times sqrt(J) and V by positive constants times J^(3/2). There is no near-flat shape in this prescribed patch.

For a tetra with outward face vectors F_i,F_j sharing an edge, the actual squared edge length is

    l_ij^2 = 2 |F_i cross F_j|^2 / |det(F1,F2,F3)|

where the determinant may use any independent triple of the four closed face vectors. This follows from the determinant/cofactor construction (equivalently |F_i cross F_j|=(3V/2) l_ij). The exact closure also makes the absolute determinants of every triple equal. Under simultaneous reversal of all four face vectors every cross product is unchanged and the determinant sign reverses, so every squared intrinsic edge length is unchanged. This establishes all three shared face edge lengths exactly, not merely its area or its total face spin.

For each common label role choose the normal n_i=A_i/|A_i| and the actual spin-j coherent leg of that direction. The physical w is the normalized compact invariant projection of their four-spin tensor product. It is nonzero (exact closure and uniform nondegenerate normals give the positive J^-3/2 squared norm compact Haar saddle documented in dual-middle-star-volume.md; parity is integer). The compact dual Theta w is the corresponding normalized LS ray with all four directions reversed, since the antiunitary intertwines the group action and takes each coherent state to the opposite normal up to its irrelevant phase. This parity partner has the same exact Euclidean intrinsic metric, including the labeled three shared triangle sides. Transport w to the real cap tetra {P,1,5,13} by b_5 inverse and Theta w to {P,1,9,13} by the corresponding dual b_9 inverse. The common triangle {P,1,13} has the same three edge lengths with the **same three vertex identifications** on both tetra. This realizes a genuine piecewise-Euclidean intrinsic metric on their union (a relative extrinsic gluing angle or all neighboring cap matching is not imposed).

The usual physical large-spin area law uses sqrt(j(j+1)) rather than j. The difference is O(1) in each label and the ratios stay in an open uniformly nondegenerate cone. The same explicit construction can be done with the exact four area eigenvalues, which have unchanged two equal a values and exact pair closure. Alternatively for the LS ray use the j-closure geometry above; after replacing all four lengths by the actual area eigenvalues the corresponding closed area-vector reconstruction gives a relative O(1/J) perturbation of the intrinsic metric. This is a joint perturbation on BOTH congruent tetra, so the assigned common lengths remain identical; it is not an assertion that a noncommuting set of six quantum length operators is exactly sharp in the finite LS ray.

## 3. Original complete unmeasured transfer of the prescribed glued intrinsic shape

Return to the entire original true complementary half positive Gram from double-extreme-star-coherence.md. At its complete forced r=0 shared datum there is no remaining interior radial interference: the two exceptional interior radials are forced to B,C, and every other tag is uniquely forced except the ENTIRE common matched side summed above. Select the normalized paired coherent cap shape w tensor Theta w; keep the unique normalized remaining trivalent or bivalent external tags. The whole half vector scalar on this prescribed shape has magnitude at least

    c (J^-5)^8 (J^-13) (J^-5/2)^2 J^11
       = c J^-47.

Here the J^11 weights are all real split physical face/radial weights of the original two-extreme route. This lower uses the actual whole local noncompact shape operator; no projection of the common side has been inserted, and no signed internal contribution of another shared datum is discarded.

On the opposite physical half use the exact k transported conjugate shape. The established double-passive exchanged-tag noncancellation identity, which applies to arbitrary complex full invariant cap rays, is

    <w_full tensor conjugate(k w_full), T_h x0>
       = sum_r ||G_r||^4 |<w_full,F_r u0>|^2
       >= c_gamma J^-94 .

All remaining unmeasured original histories and both complete shared tags are included, so none can cancel this strictly positive coefficient. The outgoing prescribed two tetra per half are actual different cells with four macro face labels and uniformly nonzero volume; their genuine common triangle is intrinsically matched within each half. In particular this is not just the existence of nondegenerate volume eigenvectors without metric interpretation. The positive spectral-moment bound from SmallAsymmetricStarPerron applies to these exact paired product directions, since their full diagonal in the proved genuine CP compression is nonnegative. For each independent macro B,C box the normalized full outgoing geometric-ray probability is at least c J^-188/rho_h^2. The disjoint colors give total squared outgoing weight at least c J^-186/rho_h^2, and the same scale summed trace on the actual positive full spectral projection at threshold (c J^-94/rho_h)^2/4. This is not a claim of a macroscopic probability limit. The tetra pairs are four real locally metric cells; other cells remain degenerate, global metric matching fails to follow from this local route, and neither global Regge stationary point nor source-free principal pressure occupation is settled.

Verification: MatchedThetaLocalMetric.lean verifies the actual finite complex Rayleigh-to-sewn Gram lower on every unit ray, exact four-vector closure and squared face norms, nonzero determinant and quantitative scaling, and invariance of the intrinsic length expression under coherent dual reversal. It passed native stock Lean 4.37.1 with standard dependencies only. Replay verifies the physical B_cap/C_side vertex-role maps, their common triangle identity, complementary transported cells and squared exponents. The noncompact theta integral identification, real invariant dual transport, explicit classical tetra reconstruction, compact coherent LS correspondence and complete shared-history lower use the established analytical physical constructions with the precise domain described above.
