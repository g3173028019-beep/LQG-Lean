[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact reduced zero-equator native facet dynamics, and positive original unmeasured two-rank slabs at arbitrary real Immirzi parameter

This is a conventional-gamma low-spin result, not the separate large-|gamma| polymer phase. When the actual equator colors of a region are zero and the true exterior is vacuum, the actual original compact geometry reduces the ordinary interior cut arrays to ONE spin for each real three-cube facet. We derive the precise sign and full radial/intertwiner tensor of this reduced 4D sector. A genuine two-rank native spatial slab then has all of its equator-zero data on its actual outer boundary, and its COMPLETE unmeasured vacuum scalar is positive at every ordinary finite real gamma. This supplies a real lower with no hidden interior h measurement, although its physical thickness shrinks on the usual refinement and it is not a full n^4 phase theorem.

## 1. Actual face geometry and one spin per physical native facet

The native Freudenthal simplices are strictly increasing primitive-coordinate chains with binary disjoint increments. Let the number of varying coordinates of a physical triangle be m (the cardinality of its total two-step increment support), so m=2,3,4. A cube equator triangle is rank1,2,3 with its two individual middle-axis increments, hence m=2. Interior body-diagonal radial triangles have m=4.

Fix a rectangular or real native staircase region, prescribe every actual equator color zero, and take vacuum exterior. For now this defines an exact color sector if some h are interior. Any native m=2 triangle has two constant-coordinate axes. Its containing cube family consists of the four Boolean choices of the lower or upper unit cell on each constant axis. If all these cubes are present, one has one constant axis at its lower and the other at its upper plane, so that triangle is a genuine h equator face of that cube. If the full family is not present but at least one member is, a true adjacent containing cube is missing along a facet containing the triangle, since the Boolean family graph is connected. The physical triangle then lies on the actual boundary. Thus every m=2 triangle has spin zero in this actual sector, either from a real equator restriction or from the vacuum exterior. These labels are the same physical colors across occurrences; no additional interior ordinary-color condition has been independently imposed.

Consider a genuine three-cube facet of the native four-mesh. Each one of its six actual tetrahedra has chain ranks 0,1,2,3 in the three varying axes. Its four triangle faces have m=2 for omitted first/last vertex and m=3 for omitted middle vertices. With the first two spins zero, the true compact Gauss polygon forces its two remaining m=3 spins equal and its actual invariant is the unique normalized bivalent singlet (including the all-zero case). The six m=3 triangles are precisely the six actual internal diagonal triangles of the three-cube, indexed by a nonempty proper middle subset of the three axes. They are linked through those six genuine tetrahedra in a connected hexagon. Hence all six have one common spin s_F and all six tetra tags are uniquely determined. Conversely every nonnegative half-integer s_F gives these genuine six bivalent tags with all perimeter triangles vacuum, so we have not lost an allowed ordinary cut state. A triangle with m=3 has exactly one constant coordinate, hence lies in a unique physical three-cube facet (one or two actual primitive cubes adjacent to it). These one-spin facet values exhaust the ordinary non-equator freedom of this sector. Every physical in-cube m=4 radial face and all its true side intertwiner tags still have their original sums; no radial bound is imposed.

The actual reduced ordinary facet Hilbert basis is one orthonormal ket per spin s_F, since the six shared labels and finite normalized bivalent tags give a unique full physical ket. The embedding into the cap is the genuine color identification, NOT a factor counting six independent copies. For example the six original physical sqrt(d_s) ordinary factors on one lower or upper facet give exactly d_s^3; when an internal facet is truly glued, the two factors yield d_s^6, one d_s for each of the six physical triangles. This is exactly the original face weight allocation. The actual outer vacuum facets have s_F=0.

## 2. Exact local reduced cube and its full orientation sign

Name a true 4-cube flag by permutation (a,b,c,d) of the axes. Its actual primal radial vertices have rank1 subset {a}, rank2 {a,b}, rank3 {a,b,c}=complement{d}. Write R_a,R_ab,R_bar_d for their radial SPINS. Denote s_d the lower-facet spin on the facet missing last axis d and t_a the upper-facet spin on the facet missing first axis a. Use the original actual rank-defined side roles C=(1,3), D=(1,2), E=(2,3), with A/B the real caps. The two nonzero possible ordinary source triangle colors are C,E, both s_d; the D source color vanishes since it has m=2. The target colors C,D are both t_a, and E target color vanishes. This is exact from the omitted-middle triangle rule of the previous section. Thus the true local side tags have colors

    D : (0,t_a,R_a,R_ab),
    E : (s_d,0,R_ab,R_bar_d),
    C : (s_d,t_a,R_a,R_bar_d).

The first two invariant tags, when admissible, are unique trivalent or degenerate versions thereof; the last retains its whole actual invariant space. The two caps are the actual unique bivalent states or vacuum, with h=0. We have not reduced the C-side tag sum or any of the fourteen original radial color sums. Their physical local K5 tensors, radial weights, and common shape identities remain in the completed cube.

For phase bookkeeping set epsilon_j=(-1)^(2j). Every permitted D-side compact parity gives

    epsilon_(R_ab) = epsilon_(t_a) epsilon_(R_a),

and the E side gives

    epsilon_(R_bar_d) = epsilon_(s_d) epsilon_(R_ab).

At the actual radial vertex {a,b}, the permutations with first directions a and b give both expressions epsilon_t_a epsilon_R_a and epsilon_t_b epsilon_R_b for its SAME fixed radial spin. Since the graph of the six unordered axis pairs connects all four singleton axes, all these products equal one common sign zeta. Thus all six rank2 radial parities equal zeta, and the four rank1 and four rank3 parities are precisely

    epsilon_(R_a)=epsilon_(t_a) zeta,
    epsilon_(R_bar_d)=epsilon_(s_d) zeta.

This comes from the original actual compact side invariants, not a choice to restrict spin parities. Inadmissible histories contribute zero. The real canonical local orientation reversal formula from PointwiseMirrorFullTransfer is the whole physical product of epsilon_m epsilon_n over original side colors and epsilon_r^(deg/2) over original radial vertices; that formula precedes and does not require reflection of h. Each s_d/t_a occurs six times as a true m3 lower/upper ordinary face; the ordinary factor is therefore +1. Six rank2 radials have exponent 2, yielding +1; the four rank1 and four rank3 radials have exponent 3, so the radial phase is

    product_a epsilon_R_a product_d epsilon_R_bar_d
       = product_a epsilon_t_a product_d epsilon_s_d

since zeta^8=1. Hence the exact reduced ordinary cube matrix has the single external phase redefinition

    F(s)=product_(four genuine lower facets) epsilon_s_d,
    F(t)=product_(four genuine upper facets) epsilon_t_a.

Its remaining scalar tensor sum is the fully original real rank-ordered local contractions and positive physical face weights. No claim that this tensor sum is nonnegative for arbitrary nonzero input and output facet arrays is made. When two genuine cubes are glued, the same physical facet spin carries its one epsilon from each side; these phases cancel on that shared facet since epsilon²=1. Vacuum exterior phases equal one. This calculation works for arbitrary actual half-integer internal facet colors, does not assume integer histories, and keeps all actual radial signs rather than dropping them.

## 3. True full radial sum is nonnegative for vacuum at one end, arbitrary actual other facet spins

Take all FOUR actual source facet spins s_d=0. Every actual source cap is vacuum. The E-side colors are then (0,0,R_ab,R_bar_d); its genuine compact polygon forces R_ab=R_bar_d. The primal rank-(2,3) radial incidence graph is connected: rank2 is an unordered pair of axes, rank3 a containing triple; each pair joins its two containing triples, and any two triples share a pair. Thus all six rank2 and four rank3 radial spins equal a common R on EVERY nonzero admissible radial history, while the four rank1 R_a can still be freely allowed. This is a genuine Gauss constraint, not a radial regulator. For each flag its C and D tags now both have (0,t_a,R_a,R), uniquely determined when admissible, and E is the normalized bivalent (0,0,R,R). The target cap is the true bivalent t_a. Hence the fully integrated real canonical local vertex scalar depends ONLY on (t_a,R_a,R) and its fixed rank roles, not on which second, third or last axes occurred. There are exactly six flags with a given first axis a. Their real local scalar is therefore the same number U(t_a,R_a,R) repeated six times. Every actual radial history's complete product after the global separable phase of section 2 is

    [positive original dimension weights] *
                              product_(four a) U(t_a,R_a,R)^6 >=0.

The real local amplitude may itself have either sign, but the even repetition is exact. All internal compact tags are unique for this restricted source; there is no remaining coherent inner tag sum whose different products could cancel this sign conclusion. The real canonical basis and consistency of each actual shared ordered tag are those of the original mixed-side description. The whole unrestricted radial sum, with its true incidence weights, is absolutely convergent by the native fixed-exterior/all-color bounds. Thus the exact reduced scalar F(t)F(0) T_reduced(t,0) is NONNEGATIVE for every actual target array t; no restriction on the size of t or the allowed radial histories. All original Lorentz group integrals are included in each real U.

The target vacuum case is symmetrical but follows the actual rank-(1,2) graph: if all t_a=0, D-side colors force all rank1 and rank2 radials equal a common R. This primal graph is connected since every singleton pair has their rank2 superset. The fixed last axis d sets the common real tuple (s_d,R,R_bar_d) at all six canonical flags with that last axis. C and E tags unique, D bivalent, so the exact product is again a product of even sixth powers times its positive face weights. Hence F(0)F(s) T_reduced(0,s)>=0 for every actual s.

In particular when both ends are vacuum the complete local scalar T_reduced(0,0) is nonnegative term by term after all local tags (which are unique there). Its actual all-radial-zero history is the original all-spin-zero cube with coefficient upsilon=v0^24>0, the finite positive spherical vacuum K5 integral to power24. Therefore

    T_reduced(0,0) >= upsilon >0

at EVERY real finite gamma, not just large |gamma|. This particular positive statement includes the full radial sum. It does not imply a general nonnegative reduced cube between arbitrary nonvacuum arrays.

## 4. Whole genuine two-rank spatial slab with positive entirely unmeasured scalar at conventional gamma

Consider the actual native region consisting of two consecutive central coordinate-sum rank antichains in an n^4 primitive box. As proved physically in NativePressureSeam, every genuine equator triangle in this two-rank region is a true outer boundary triangle: its containing Boolean square would span three integer ranks, so cannot lie wholly within these two consecutive ranks. More generally every m=2 triangle is also a true boundary triangle of that region because its complete containing four-cube family has the same three ranks. The missing cube implies a true boundary via a shared facet containing the physical triangle. Thus choosing the actual initial/final exterior state fully vacuum fixes ALL its h and m2 colors zero as true outer boundary data, not as an interior observation or a retained h=0 projection. Its complete original physical histories are exactly of the reduced facet form proved above. All shared-facet m3 colors, potentially any half-integer, and every ordinary radial spin and side tag present in the actual model are freely summed.

Every cube of the first rank has ALL its source facets on the actual initial exterior of this slab. Its four source facet spins are therefore vacuum; its target facets may lie on the intermediate cut and have arbitrary spins. Every cube of the second rank has all target facets on the actual final exterior, so its output array vacuum and its input array unrestricted. Within each rank cubes are an actual antichain with their true disjoint cap tetra sectors and shared physical face colors; the only intermediate facet spins are the genuine one-per-facet labels just identified. The original same-label identity gluing combines them exactly. The phase F of each intermediate physical facet occurs once as the genuine outgoing factor of its preceding cube and once as the incoming factor of its succeeding cube, and cancels; all exterior phases +1. By section 3 every term in this fully integrated ordinary facet-spin sum is nonnegative. This is not a sector expansion where other h histories could have been discarded; all h are actual exterior vacuum data of this particular physical region. Absolute convergence of the original fixed-exterior native region (or its true grouped full operator theorem) justifies this reordering.

Let N be the total number of actual native cubes in these two ranks. Selecting now the single intermediate facet VACUUM term within that legitimately nonnegative entire scalar yields

    <Omega_final,U_two-ranks Omega_initial> >= upsilon^N >0.

Every constituent local scalar in that term is its complete true T_reduced(0,0), hence its unmeasured radial and shape sums are retained. No spin observation at the intermediate shared facets was used: selecting one term of a positive already exact scalar sum is solely a rigorous lower. The original full all-h cube bound provides the upper ||U_two-ranks||<=C_gamma^N. This is a concrete positive bulk-area-size spatial layer of the conventional Lorentzian model at every fixed real gamma, with growing many genuine native cubes (N at least c n^3) and arbitrary intermediate ordinary and radial quantum histories. Its physical coordinate-time thickness is still O(h) for mesh spacing h, as in the genuine native antichain construction; it is NOT a fixed-nonzero-thickness four-dimensional continuum theorem.

For a deeper multi-directional region the zero-h restriction may itself become an interior history condition; even if that sector is chosen, intermediate cubes then generally have neither source nor target array all vacuum. The local full reduced scalar is signed in general and we have not proved the even-repetition positivity in that case. Thus we do not extend the positive slab lower to the unrestricted full n^4 signed amplitude at conventional gamma. The exact one-spin/facet reduced tensor and phase cancellation remain valid as an analysis of the actual zero-equator sector there. They isolate the genuine remaining low-h interaction problem as a scalar facet-spin tensor network with local allowed nonmetric radial/shape fluctuations, not an imposed semiclassical ansatz.

Verification: NativeZeroEquatorSlab.lean records the finite bivalent/real sixth-power and parity guards. The independent exact replay constructs all true primitive flag/facet face roles, each six-triangle m3 count, both connected radial equality subgraphs, exact sixfold first/last flag multiplicities and actual parity assignments. The physical global h-zero reduction, real local phase/sign estimates with canonical rank normalization, true radial-sum positivity at one vacuum end, and full native slab lower are analytical deductions from the original spin-foam contraction and native physical cut theorems. No hidden measurement, replaced transfer or arbitrary-depth sign claim is made.