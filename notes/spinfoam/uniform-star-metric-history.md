[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Geometric histories of the actually propagating opposite-curvature caps: exact link preservation obstruction and causal type in the fixed original family

The uniform star regular 36/36 geometry admits true original unmeasured transitions between opposite intrinsic curvature branches at every positive even depth for almost every fixed metric target, with the same sixty physical area labels. We now identify exactly what this means for a length-Regge interpretation on the FIXED original repeated 24-cell strip. Its actual equator link triangulation is shared between the two endpoints of each band. For the complete two-modulus regular family, equality of that common link metric determines ALL cap parameters and branch signs. Thus the established ordinary unmeasured transition between opposite branches cannot be represented by an everywhere length-compatible history on this fixed strip, even through arbitrary other intermediate length metrics. A strictly positive endpoint length mismatch also quantifies the needed geometric defect in approximate length histories. Independently, any all-spacelike Lorentzian length filling between two members of this family must be an equal-cap filling as just proved, and whichever small axial offset is chosen, at least four true radial hinges necessarily have six inequivalent timelike sectors. This is a precise geometric characterization of the original positive quantum propagation, not a new model or a claim of a general obstruction to LQG.

## 1. The physical shared link lengths determine the full regular cap family

Fix the same actual h and b, and the exact two-modulus family from uniform-star-two-shape-moduli.md. Put l=L/2, R=b/l; the actual cap vertex P and middle vertex i have axial positions -l,+l. The rank-one and rank-three vertices have common radius R and opposite axial positions +d,-d with |d|<l/2. In every matched edge the actual relative angle has cosine c_e, either strict acute or obtuse root of the true area equation. Every nonmatching edge of the physical equator link has corresponding squared length

    s_x=R²+(d-l)²  (rank one to middle),
    s_z=R²+(d+l)²  (rank three to middle).

Their signed difference gives exactly p=ld=(s_z-s_x)/4. Their ordinary mean is

    m=(s_x+s_z)/2 = b²/l²+l²+d²
                    = l²+(b²+p²)/l².

In the specified thin cap length box l⁴<b² (strongly uniform), the function a -> a+c/a for c=b²+p², a=l², is strictly decreasing. Explicitly if a_1,a_2 have the same mean, the cross-multiplied equality is

    (a_1-a_2)(a_1 a_2-c)=0.

Since a_1²<c and a_2²<c, their positive product is also strictly less than c. Hence a_1=a_2. Positivity of l and p=ld then give exactly the same l,d in both caps. This uses actual labeled nonmatching link edges and does not permute physical ranks.

The matching link edge e=(x,z) has the actual length squared D_e=4d²+2R²(1-c_e). Once l,d coincide, equality of these twelve actual D_e forces equality of each c_e. The two allowed roots are distinct everywhere in the regular box; their branch choices must be identical. Therefore within this whole two-modulus physical area-level family the labeled physical 36-edge equator metric determines the complete intrinsic 50-edge cap metric, with its branch assignment. Distinct cap geometries in the family cannot share the same complete link metric. This is compatible with exactly the same sixty triangle spin areas, since triangle areas alone are not the length metric.

## 2. Consequence for the actual original full quantum opposite-curvature bridge

In every actual original four-simplex (P,Q,x,i,z), its two boundary cap tetrahedra (P,x,i,z) and (Q,x,i,z) contain the same equator triangle (x,i,z) as a genuine physical face. A length-compatible Lorentzian or Euclidean Regge metric on this simplex requires all three edges of that equator triangle to have identical lengths as viewed from the two cap tetrahedra. Every one of the 36 link edges is in one of these actual triangles, and matching across the true side tetrahedra enforces this on the common link. Consequently any one-band fully length-compatible geometry preserves exactly the equator link metric. In an iterated history on the ORIGINAL fixed strip triangulation the same physical labeled link is used across each step; the common intermediate cap length metric must agree when viewed from its two neighboring bands. Thus link metric preservation telescopes through arbitrarily many actual length-compatible bands. This observation does not require the intermediate cap to belong to our two-parameter family, and does not invoke Regge vacuum stationarity. It fails as a necessity only if the triangulation or ordinary length compatibility itself is changed.

Take the true all-acute globally matched regular metric source v and any of the almost-everywhere fixed all-obtuse regular metric targets w of uniform-star-curvature-bridge.md. Those physical rays have opposite intrinsic six-middle-hinge curvature branches, same actual exterior area labels, and strictly positive ORIGINAL unmeasured amplitude at every positive even depth. Section 1 now proves their complete equator metrics differ. By the exact preservation law in the fixed original strip, NO finite chain of everywhere length-compatible bands with these specific endpoint metrics exists, even with arbitrary intermediate length metrics. In particular the rigorous nonzero quantum transition cannot be represented solely by such ordinary length-preserving trajectories between the specified metrics. This is a real content of the shape-changing quantum transition; it is not a claim that a finite quantum coherent tag is an exact sharp eigenstate of all noncommuting edge lengths, or that a positive number heuristically decomposes into nonnegative path probabilities.

There is a uniform quantitative geometric version for compact regular chart boxes. Consider the actual normalized squared-link-length vector in R^36 obtained by dividing every link squared length by J. At fixed normalized a_e/J,b/J in their compact actual ratio boxes, its images of the all-acute and all-obtuse charts are disjoint by section 1. The separation is uniformly bounded below by a positive constant delta in the sup norm even as actual ratios vary: otherwise take a sequence approaching zero separation, extract a subsequence of BOTH sets of compact chart parameters and the same normalized spin ratio list, use continuity of their two strict roots, and obtain equal normalized link vectors on different branches at the limit, contradicting section 1. All strict margins persist on these compact boxes. This also works for any two distinct fixed branch patterns, using their finite count.

For any k-band approximate metric assignment in this same strip, if one assigns a single consistent labeled link squared-length vector q_j to each consecutive slice, define D_j=||q_j-q_(j-1)||_infinity. This is a direct minimal squared-length matching defect across that actual band's shared link, regardless of whether it is caused by mismatching side lengths or relaxing the length interpretation. For the two stated opposite-branch endpoints,

    sum_(j=1..k) D_j >= ||q_k-q_0||_infinity >= delta J.

Thus at least one actual band has a link-length-squared discrepancy >=delta J/k (or the intermediate slice itself is not representable by a consistent length vector). This quantifies a necessary geometric discrepancy budget if one attempts to model this already established positive fixed-strip quantum propagation using approximate length histories. It is not a probability bound on individual quantum radial histories or a general continuum no-go, and allows the per-band normalized discrepancy to vanish as k grows. It is a genuine endpoint metric comparison, independent of the previous low-radial-cost boost-escape inequality.

## 3. Every equal-cap Lorentzian spacelike-facet filling in this family has the stated causal-sector issue

The uniform-star-lorentzian-strip.md construction gave explicit all-spacelike-facet complete Lorentzian length supports in the equal-cap d=0 family; uniform-strip-radial-holonomy.md proved all fourteen radial hinges have four or six timelike sectors there. We now characterize what happens throughout the exact two-modulus family whenever such a nondegenerate spacelike-facet Lorentzian length filling is possible, without assuming the small-d geometry has the same explicit common S interval.

At an individual true cap tetrahedron choose signed axial coordinates P=(0,0,-l), i=(0,0,l), x=(X,Y,d), z=(X,-Y,-d) in its genuine Euclidean three-space, where X²+Y²=R², X,Y>0 are the actual transverse matched-edge half-angle components. The equator triangle based at i has vectors M+N and M-N, with

    M=(X,0,-l),  N=(0,Y,d).

Its area squared is exactly a_e²=|M×N|²=(X²+l²)Y²+X² d². The foot of P onto this triangle plane is i+alpha*M+beta*N, determined by the two linear projection equations using (P-i)·M=2l², (P-i)·N=-2ld. Their Gram determinant equals a_e², so elementary inversion gives

    alpha=2 l² Y²/a_e²,
    beta=-2ld X²/a_e².

The barycentric weights of the foot are consequently

    w_x=(l²Y²-ld X²)/a_e²,
    w_z=(l²Y²+ld X²)/a_e²,
    w_i=1-2l² Y²/a_e².

The middle weight is strictly positive for EVERY actual acute or obtuse root in the thin box. To verify, X² must exceed l²: otherwise a_e²=(X²+l²)Y²+X² d²<=2l²R²+l^4/4=2b²+l^4/4<9b²/4, since |d|<l/2, l^4<b². But the actual macro box gives a_e>2b. Hence X²>l² and

    a_e²-2l²Y²=(X²-l²)Y²+X²d²>0.

When d>=0 we have w_z>0, regardless of whether w_x is positive, zero, or negative. When d<=0 we have w_x>0. At d=0 both are strictly positive.

Now suppose two exact caps in this family actually bound a fully length-compatible nondegenerate all-spacelike-facet Lorentzian strip. As already proved, they have identical complete cap metrics. At each true 4-simplex, their apices P,Q therefore have identical spacelike squared distances to the three vertices of its positive-definite equator triangle. Their orthogonal foot p in that Euclidean plane is the same (differences of those three squared distances determine the two planar projection coordinates). Their normal components in its Lorentzian 1+1 orthogonal plane have the same strictly positive squared norm h², the actual cap altitude squared. Because the P-Q edge is contained in a spacelike tetrahedron it is spacelike. Two equal-norm spacelike vectors in the same spacelike normal cone have nonspacelike difference (using the unit hyperbola gives 2h²(1-cosh delta_theta)<=0). Hence the two apex vectors are in opposite normal spacelike components, with P-Q squared length 4S>4h² (equality would make the simplex affinely degenerate). A Lorentz transform in this normal plane aligns their spatial difference along the z axis; their orthogonal midpoint is purely timelike and nonzero. Thus, up to its time sign, the local geometry MUST have the form P=(T,+sqrt(S),p), Q=(T,-sqrt(S),p), T²=S-h²>0, as in the earlier exact equal-cap construction. There is no additional normal geometric freedom to evade the following cone calculation while preserving these lengths.

At a radial hinge P-Q-v, the actual projection of p-v into the true Lorentzian normal plane to the hinge is timelike by the previous Gram formula (-t T²/alpha<0 with t=|p-v|² and alpha=t-T²>0). If the OTHER TWO equator vertex weights w_w,w_y are positive, that projected vector is a strictly positive linear combination of the two actual projected side rays. As each side tetrahedron is spacelike, the two rays are spacelike and hence in opposite spatial cones (same-cone positive combinations could not be timelike). Their convex sector possesses exactly two distinct null rays and one complete timelike cone, as proved geometrically in the preceding radial holonomy note. The conclusion does not require knowing the sign of the third weight, since the foot measured from v is w_w(w-v)+w_y(y-v) exactly.

For d>=0, at EVERY rank-one radial hinge v=x, both other weights w_i,w_z are positive in ALL its incident cells, independently of the selected acute/obtuse roots. There are six true incident cells at each such hinge. Consequently its normal disk has six distinct timelike sectors and twelve null directions, just as in the earlier explicit d=0 geometry. There are four such rank-one hinges. For d<=0, the same argument holds for EVERY rank-three hinge v=z because w_i,w_x>0, again four hinges of degree six. For d=0 all three weights are positive, and the stronger previous statement about all fourteen hinges applies. Therefore nowhere in this complete exact regular two-modulus cap family can a fully length-compatible nondegenerate all-spacelike-facet Lorentzian filling of the original strip be causally regular at EVERY radial hinge. This statement is limited to the actual fixed same-area family and original strip; it does not establish such irregularity for arbitrary independent cap areas, other refinements, or the full Lorentzian EPRL dynamics.

Thus the new positive exact-area, spacelike-facet 4D metric supports and the actual original unmeasured opposite-curvature transitions have a well-defined but nontrivial physical relationship. The geometry tells us which strict length histories cannot be used to explain the already proved quantum shape-changing propagation. It does not negate that propagation or imply anything about the sign of an uncomputed amplitude. In particular it does not replace the remaining finite local crossed Lorentzian tensor noncancellation of macro-seam-frozen-interior.md with a general length argument.

Verification: UniformStarMetricHistory.lean records the exact link mean factorization/thin monotonic uniqueness and genuine foot area algebra/positive barycentric numerators. The actual global link incidence, compact normalized separation, telescope and Lorentzian normal-plane causal proof are supplied above, relying only on the earlier explicit original geometry and positive amplitude. Stock Lean check pending in this lane; no full build, model variation, numerical group cutoff or paper-correction.
