[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual positive production of two nondegenerate quantum tetra volumes in the original full mirror EPRL band

Start with the SAME matched growing reflected h family, its actual immutable 24-cell Lorentzian graph, and the true bivalent cap source X_b. The two previous disjoint-star modifications supplied actual trivalent macro area/angle changes. Here the two physical stars INTERSECT in exactly one reflected matched pair of tetrahedra, creating genuine four-valent locally nondegenerate geometry at those two tetrahedra. The whole actual positive theta shape operator controls their arbitrary selected tags. By choosing a true high triple-flux spectral state close to an explicit nondegenerate closed LS tetra, we obtain a strict polynomial lower on the original unrestricted transfer amplitude AND a lower on an actual outgoing local-volume event in the true state, without assuming any unknown intermediate regularity.

In the following all constants are uniform in the comparable growing h family and fixed ordinary real gamma. We construct a unit physical mirrored target X_V with exactly two chosen tetrahedra supported in |Q_signed|>=c J³ (intrinsic quantum volume of order J^(3/2)), and prove

    <X_V,T_h X_b> >= c' J^-71,
    <X_V,S X_b> >= c_epsilon J^-41-epsilon/polylog J,
                   S=T_h/rho_h.

The actual probability weight of the two-volume event in the entire outgoing normalized vector S X_b is at least the square of the latter bound, independently of arbitrary other target colors/tags. This is a positive local geometry-production mechanism from a macroscopically punctured nonregular source. The other 22 tetrahedra are bivalent or trivalent, so this is NOT a globally nondegenerate matched Regge cap, nor a claim of order-one normalized propagation or positive principal occupation for a specified regular macro cap.

## 1. Two actual intersecting mirror seam stars and their real color/shape route

Use the original rank-one frozen seam vertex x=4 and rank-three frozen seam vertex z=7, both fixed by the known pointwise reflection of bits 0/1. Their actual rank-|1,2| and rank-|2,3| incident edge sets are

    D_x={(4,5),(4,6),(4,12)},
    D_z={(3,7),(5,7),(6,7)}.

Both stars are reflection invariant. Their affected link flags overlap in EXACTLY the actual two triangles (4,5,7),(4,6,7), the reflected pair at the real matched seam edge (4,7). Eight other flags contain just one of x,z, and fourteen contain neither. The graph of zero/zero unmatched edges after excluding both stars has the two isolated vertices x,z and one remaining connected 12-vertex component; on BOTH genuine half disks all other vertices join the remaining seam. These are exact combinatorial facts of the true poset link, checked in MatchedLocalVolumeGeometry.lean and its independent replay.

Take positive integer spins l_x,l_z comparable to J, of unequal fixed ratios, with l_z-l_x>=delta J and l_x+l_z<=2 min_e a_e-delta J, a_e the actual growing equal matched h dimension in spin units. This is possible by choosing two distinct sufficiently small positive ratios to J below the fixed minimum of all matched a_e/J, and rounding. The actual four-label list (a,a,l_x,l_z) is strictly polygon admissible, and obeys the signed nonresonance margin of the already established true whole theta lower: every |+/-a +/-a +/-l_x +/-l_z|>=delta' J. Indeed if the two signs of a cancel, the minimum is the positive difference l_z-l_x; if equal, the minimum is at least 2a-l_x-l_z. All parity conditions are satisfied by the actual integer-rounded spins.

Keep every original matched slice label a_e in the target; add l_x to D_x and l_z to D_z. Keep other unmatched labels zero. Incoming source is the true bivalent X_b with original matched labels, all unmatched zero. At the fourteen unchanged target tetrahedra use their ordinary unique bivalent tag; at the eight singly affected tetra use the ordinary unique normalized trivalent (a,a,l_x,0) or (a,a,l_z,0). At the two overlapping flagged tets choose the genuine four-valent (a,a,l_x,l_z) tag described below, reflected to its partner under the real compact dual, so X_V is again a genuine positive rank-one half-HS state. It need not be an ordinary unfiltered regular LS tag. The endpoint preparation intentionally selects the high-volume quantum geometry at these two tetrahedra, not an intermediate projection along the band's dynamics.

## 2. Local closed flux construction and actual large-spin coherent triple observable

We explicitly construct the intrinsic four-face flux geometry at an overlapping tetrahedron, with lengths a,a,l_x,l_z. Let R=sqrt(l_x²+l_z²) <2a, and set four real flux vectors

    v3=(l_x l_z/R, 0, l_x²/R),
    v4=(-l_x l_z/R,0,l_z²/R),
    v1=(0, sqrt(a²-R²/4), -R/2),
    v2=(0,-sqrt(a²-R²/4), -R/2).

They have exactly the prescribed true lengths, sum to zero, and v3 dot v4=0. The oriented triple v1 dot (v3 cross v4) has magnitude

    l_x l_z sqrt(a²-R²/4) >= c0 J³.

There is thus an actual nondegenerate closed tetrahedral face-flux geometry, all normalized directions lying in a uniform compact nondegenerate patch for the fixed spin ratio family. This is a local intrinsic tetra geometry, no gluing of the other degenerate caps into a global metric is inferred. The cleared exact triple squared is (4a²-l_x²-l_z²) l_x² l_z²/4>0, checked in the finite leaf with the true signed nonresonance margin.

Let I be the actual normalized ordinary compact LS invariant for these closed normals: project the tensor product of spin-coherent rays by the true diagonal SU2 average and normalize. On its genuine invariant tag space use the Hermitian gauge-invariant signed triple operator

    Q_signed = J_1 dot (J_3 cross J_4)

with the true angular-momentum operators on three distinct physical legs. Its absolute value is the intrinsic quantum tetra volume-squared proxy (the conventional geometric volume adds a fixed constant and square root; we do not assume an embedding-dependent AL orientation coefficient). In this actual regular closed shape one has

    <I,Q_signed I>/J³ = (v1 dot (v3 cross v4))/J³ + o(1),
    Var_I(Q_signed/J³)=o(1).                                (1)

A direct argument is included to ensure this is not an unverified classical replacement of the invariant. Write z_i for the unit coherent spinors with these normalized vectors and j_i these actual four spins. Their group-average denominator is the integral of prod_i <z_i,g z_i>^(2j_i). On the fixed compact family of nondegenerate closed shapes, the only common stabilizers of all distinct rays are the compact centers +/-1. Away from their fixed neighborhoods the product modulus is exponentially suppressed uniformly in J (some ray displacement is uniformly nonzero, and all spins macro). Near each center the local modulus is bounded by exp(-cJ |theta|²), because the actual closing normals give the positive-definite quadratic form sum_i (j_i/J)(Id-n_i n_i^T), uniformly. The two center phases agree by the even total spin parity (here each spin is integer).

At g=exp(i X dot sigma/(2 sqrt J)), expand the exact spinor matrix overlap. The linear exponent i sum_i j_i n_i dot X/sqrt J cancels by closure. The leading real exponent is -1/4 sum_i (j_i/J)(|X|²-(n_i dot X)²). Haar measure supplies J^-3/2, so compact Gaussian dominated convergence and the tail bound give a strictly positive leading denominator bounded below by c J^-3/2. In particular projected I is nonzero uniformly in this construction.

The triple operator and its square are compact invariant, hence can be inserted on one side of the same group average to compute their expectation in I. In the actual spin-j symmetric tensor realization J^alpha=(1/2) sum of Pauli alpha on the 2j spin-half slots. The ratio of a single generator coherent matrix element at the above g to the no-insertion coherent overlap is j n^alpha+O(sqrt J) uniformly for bounded X. With two generators on a leg, terms on different spin-half slots have the leading product j² n^alpha n^beta and terms on the same slot are only O(j); these ratios have the corresponding relative o(1) at fixed scaled X. Because Q_signed uses three distinct physical legs, after dividing by J³ its leading normalized insertion is the actual triple of classical v_i/J; after dividing Q_signed² by J^6 the leading insertion is its square. These statements follow directly by the symmetric tensor expansion, not by commuting distinct generators on the same leg. For domination outside fixed scaled X, an insertion replaces at most two spinor overlap factors per affected leg, leaving the same exponential/Gaussian suppression times a polynomial in J bounded after the indicated normalization. This also handles the isolated possible zeros of the overlap without dividing by them. The fixed compact Gaussian limit and dominated tail thus prove (1), uniformly on the selected ratio family. The same holds for the reflected conjugate tag; orientation may reverse its sign but not |Q_signed|.

Take a fixed c1>0 smaller than the uniform leading triple ratio. By (1) and Chebyshev the exact invariant spectral projection H_V=1_(|Q_signed|>=c1 J³) has ||H_V I||²->1. For large J choose the following genuine endpoint invariant

    I_V = H_V I / ||H_V I||.

It is unit, physical and tends in norm to the ordinary LS invariant, with its high triple magnitude supported EXACTLY rather than only with high probability. This last endpoint preparation matters: an exponentially or polynomially small transition overlap with the unfiltered I alone would NOT have implied a lower in the high-volume event, since it could come from the small complementary tail. The true theta bound used below is a uniform positive shape-operator bound for arbitrary tags, so replacing I by this well-defined physical endpoint tag loses no required local estimate. No shape projection is done at any intermediate step of the ordinary amplitude.

## 3. A legitimate shared Kraus lower with the actual variable four-valent seam tag

Select the actual shared seam radial labels r_x=l_x at x=4, r_z=l_z at z=7 and zero at all other real seam vertices. Every zero/zero unmatched edge forces its incident radials equal. By the real exact graph in section 1, all nonshared half radials are uniquely forced to zero by the fixed zero cut vertices; the two isolated high radial vertices are themselves on the actual cut and fixed. This is not a cutoff of a coherent inner radial sum; it is an admissible shared datum for which no other inner radial values survive.

At every active unmatched edge through x or z, the physical side labels are (0,l,l,0) and its bivalent tag is unique. At the unchanged unmatched edges all four labels are zero. At every matched edge neither active vertex is present its side tag is bivalent (a,a,0,0); where exactly one active vertex is present its side tag is the unique trivalent (a,a,l,0). The ONE remaining variable side tag is at the actual matching edge (4,7) on the common seam, with the four labels (a,a,l_x,l_z). It is an actual shared Kraus tag index, not a sum over an interior half geometry. At the reflected overlapping cells, the outgoing cap tag is the chosen I_V and its physical reflected dual.

Fix the other shared tags (all unique). We may take the complete orthonormal identity in the remaining real shared seam invariant space in any basis, or use Cauchy-Schwarz on its coefficient vector to bound the sum of squared moduli by the squared contraction against any ONE normalized tag. Choose the normalized seam tag corresponding to I_V under the canonical actual theta slot identification. The local theta at an overlapping flag has its two four-valent hubs the outgoing cap and the matched side C; A is the high bivalent midpoint, and the active two unmatched sides are bivalent low midpoints. Their three true path colors are a,l_x,l_z and the direct color is a (with all original midpoint vacuum links). Hence the local scalar contracted with that actual normalized shared tag is exactly the true Gram expectation

    <I_V,Q(a,l_x,l_z;a) I_V>

up to the genuine unitary slot/dual conventions. This is positive, and by the earlier whole-theta-shape-gram-floor result on the strict signed-nonresonant comparable four-label cone its uniform lower is c J^-13/2 for ANY unit invariant. The physical bound combines the true theta comparison to G^dagger G with G>=c J^-3/2 uniformly and the lateral rank factor of order J^-7/2. Thus it applies to this exact high-volume projected tag, not merely to a coherent or trivalent slice.

The ordinary real mirror CP formula sums actual squared half amplitudes over the genuine shared seam datum (including the variable tag). Our chosen other shared labels force all interior labels/tags as above. Selecting the square of this one normalized linear combination of the genuine seam tag coefficients is a rigorous lower by the exact shared identity (equivalently rotate the shared tag basis and select one true Kraus coordinate). It does NOT assert that an arbitrary individual interior radial history inside a coherent Kraus amplitude is positive. The half-amplitude is a product of the real integrated local scalars and physical half weights on this forced graph. The reflection supplies its conjugate in the complete scalar; thus every other actual shared history remains present and nonnegative in this PARTICULAR positive-source/positive-target matrix element. The root reflection parity F depends on the two matched seam colors, both unchanged in source and target, so the original T_h cross scalar has the same sign as this CP rephased scalar.

## 4. Quantitative original uncut positive amplitude and true high-volume output event

In the actual chosen full route:
* Fourteen cells are the previous ordinary bivalent high triangle U_a>=c d_a^-5/2.
* Eight singly affected cells are the ordinary strict three-high-spin theta Q(a,l,0;a)>=c J^-5 at fixed real gamma.
* Two overlapping cells have the four-label Q(a,l_x,l_z;a) expectation on I_V, uniformly >=c J^-13/2 as above.

All these are the complete actual noncompact integrated vertices with their physical vacuum factors, not selected local charts. Their product thus has a rigorous lower c J^(-14*5/2-8*5-2*13/2)=c J^-88. The ordinary exterior face factor has its twelve matching macro dimensions once each, and six additional macro target-only slice dimensions with half-weight, giving J^(12+3). The two active real radial dimensions each carry their ordinary weight J, so the total face factor is J^17. The complete original positive shared-datum lower therefore proves

    <X_V,T_h X_b> >= c J^(17-88)=c J^-71.

Using the verified new absolute whole-pressure upper rho_h<=C_epsilon J^-30+epsilon polylog gives the original relative lower

    <X_V,S X_b> >= c_epsilon J^-41-epsilon/polylog J.        (2)

This is a physically explicit mechanism producing positive local nondegenerate quantum geometry from the sparse macroscopic bivalent network. It does not claim the raw amplitude is unsuppressed or improve the lower exponent of rho_h beyond the existing bivalent family.

Let P_V be the actual outgoing Hilbert orthogonal spectral test that BOTH of the indicated actual reflected tetrahedra have |Q_signed|>=c1 J³ on their physical compact tag spaces, retaining every other color/tag degree of freedom. If outside the chosen cap color range the observable has differently allowed labels, define their corresponding genuine same threshold test; it makes no difference to the following lower. The two local tetra observables act on distinct actual cap factors and commute. The prepared X_V lies exactly in the range of this true event by construction, and is unit. Thus the entire true unrestricted output has unconditioned high-volume weight

    ||P_V S X_b||² >= |<X_V,S X_b>|²
                    >= c_epsilon J^-82-2epsilon/polylog J.

No intermediate volume measurement or relative postselected normalization is used. This is a definite nonzero observable weight in the original full physical propagation for the two genuinely nondegenerate local geometric tetrahedra, even if other components of the complete output are entirely nonclassical. The lower is polynomially small and does NOT establish an order-one classical volume distribution, full semiclassical geometry, or chosen tetra principal occupation.

Since both endpoints are mirrored PSD HS vectors and (2) is a true positive direct scalar, the already verified positive spectral moment argument also gives each actual endpoint a genuine positive spectral projection above r(J)/2 with norm-square >=3 r(J)^3/8, r(J) the right side of (2). Their actual unmeasured all-depth adjacent positive self returns are therefore nonzero, with the corresponding explicit polynomial/exponential depth-dependent lower. This is not a uniform positive high-top overlap. The distinct actual stationary geometry detector correlations already established in principal-flux-geometry.md remain the statement at the true pressure principal mode itself. The current new result adds positive local NONDEGENERATE volume production; its wider geometry/pressure-scale relation remains the next central question.

## Verification

MatchedLocalVolumeGeometry.lean checks the true actual star intersection and mirrored shared side, 2/8/14 cell decomposition, both half radial routes and full rank, the uniform signed-sum gap from the actual chosen macro spins, the exact cleared positive triple square of the closed geometry, and physical exponent accounting. The independent matched-local-volume-geometry-replay.py checks the graph/radial facts directly. The positive seam tag Gram contraction, complete original amplitude, uniform actual LS expectation/variance and true final observable lower are analytical proofs with the stated geometric scope, not claimed end-to-end kernel facts merely from the finite leaves.
