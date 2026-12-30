[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True nonvacuum boundary connected screening in the original large-real-Immirzi native four-dimensional bulk

Use the actual completely unmeasured multidirectional vacuum phase of NativeLargeGammaBulkPressure, at fixed sufficiently large absolute real gamma. This gives a new nonvacuum exterior result: the connected normalized spin-network excitation amplitude between two separated actual physical boundary facets decays exponentially in their primitive-cube graph distance. It concerns true original exterior states and the FULL interior history sum, not a color observation along the bulk, a probabilistic correlation or a postulated continuum mass gap.

## 1. Actual legal localized boundary excitations and their exact polymer activities

Take an external lower or upper genuine 3-cube facet of one boundary primitive cube v, i.e. one constant primitive coordinate at the actual exterior of the region. The native three-dimensional facet has six true tetrahedra and six *interior* triangular faces that span its body diagonal (their middle subset is one of the six nonempty proper subsets of its three varying axes). On all six such triangles choose the same nonzero finite spin j (integer if desired), keep every other exterior triangle vacuum, and at each of the six facet tetrahedra take the unique normalized bivalent invariant with these two equal nonzero incident face spins and the other two zero. Thus all true compact Gauss constraints are satisfied. Its boundary state is a genuine unit spin-network basis ket, orthogonal to the all-zero exterior state. Those six excited face labels have exactly three varying primitive axes and their sole constant axis on the true outer plane. Therefore they belong to this ONE primitive cube; no other primitive cube of the region contains those triangles. All facet perimeter triangles stay vacuum and the other exterior tetrahedra stay in their actual vacuum state. This is a strictly local exterior spin-network loop excitation, not an isolated inadmissible nonzero face. One may also use any other genuine unit exterior state supported on the one cube's actual outer facet and orthogonal to the local vacuum under its physical common boundary labels.

Choose an excitation X on an actual lower exterior facet at cube a and an excitation Y on an actual upper exterior facet at distinct cube b. The corresponding whole exterior vectors include the vacuum on the rest of their initial/final physical cuts. Their components do not share a nonzero boundary face since each changed face is unique to its own primitive cube. Their graph distance d(a,b) is in the conservative native cube interaction graph G (adjacent whenever closures meet, maximum degree D<=80). The cubes and chosen finite excitation spins may be selected at any separation for which these true exterior facets exist.

Let U be the full original native four-volume operator on the actual exterior Hilbert spaces, with all h, ordinary/radial labels and compact tags unmeasured. In the common spin-real vacuum phase set the scaled amplitudes

    Z     = upsilon^-N <Omega_final, U Omega_initial>,
    Z_A   = upsilon^-N <Omega_final, U X>,
    Z_B   = upsilon^-N <Y, U Omega_initial>,
    Z_AB  = upsilon^-N <Y, U X>.

Here upsilon is the genuine positive per-cube vacuum tensor coefficient, Z>0 in the already proved real large-|gamma| regime, and the scale cancels from all normalized ratios. Introduce independent complex bookkeeping variables xi,zeta for the linear source and target boundary functionals, i.e. use source Omega+xi X and target functional <Omega|+zeta <Y| (zeta is the analytic bra coefficient, not a conjugate of xi). The actual entire amplitude polynomial is exactly

    Z(xi,zeta)=Z+xi Z_A+zeta Z_B+xi zeta Z_AB.

The true small-defect expansion T_gamma/upsilon=P_vac+Delta_gamma of NativeLargeGammaBulkPressure applies without change. Write e=||Delta_gamma||. The physical exterior excitation at a forces a defect at cube a since a local true vacuum map annihilates its nonzero facet color; similarly the target at b forces a defect there. In any actual full defect subset, connected components not containing these cubes have exactly the same scalar activities z(P) as in the vacuum expansion. A component containing a can carry a marked source activity z_A(P), one containing b a target activity z_B(P), and one containing both can carry z_AB(P). These are the complete physical cluster contractions of those defects, vacuum boundary on all their other local faces, and the indicated actual unit excitation(s) on their true exterior facet(s). Consistency across the original face cuts is exactly that of the previous defect factorization; no shared exterior color can connect two different marked components because the changed faces are unique to their respective local cube. The boundary excitations cannot produce a mark on an unmarked component through an independent spectator label. The same norm-product estimate on the true cut shows

    |z(P)|, |z_A(P)|, |z_B(P)|, |z_AB(P)| <= e^|P|

for available marks; for a cluster not containing the corresponding cube that marked activity is identically zero. This uses actual unit boundary states and genuine vacuum maps elsewhere. Thus the exact polymer expansion of Z(xi,zeta) is the same nonadjacent connected-component sum with activities

    z_(xi,zeta)(P) =
      z(P) + xi z_A(P) + zeta z_B(P) + xi zeta z_AB(P),

where the marked activities vanish unless their cube(s) are contained in P. This is an equality for the original amplitude by its finite true defect expansion and physical factorization, not a formal statistical model introduced to approximate the spin foam.

## 2. Uniform complex subset ratios and exponentially local response to one boundary mark

Let Z_zeta(W) be the finite polymer polynomial on any subset W of the actual cube graph, with activities z_zeta(P)=z(P)+zeta z_B(P), i.e. xi=0. We allow complex |zeta|<=1. Activities obey |z_zeta(P)|<=2e^|P|. As in NativeLargeGammaBulkPressure, with u=e 2^(D+1), choose gamma sufficiently large that D²(2u)<=1/2 and 4u<=1/2. The same elementary ratio recursion therefore yields all complex Z_zeta(W) nonzero and

    R_zeta(W,v)=Z_zeta(W)/Z_zeta(W-v),
    |R_zeta(W,v)-1|<=4u<=1/2                        (1)

uniformly over every subset W, marked position, complex zeta in this disk, and actual box volume. These are complex ratios, not an assumption of positivity for the deformed boundary condition. At zeta=0 the physical vacuum ratio is the previously established real positive one. The uniform complex nonzero bound also ensures the ratios are analytic in zeta throughout the disk.

We prove their sensitivity to the mark at b is exponentially local. Fix kappa>0; we can take kappa=1 by choosing |gamma| sufficiently large again. Require in addition

    D² u exp(kappa) <= 1/2,
    C_kappa(e) := 2(D+1) sum_(k>=1) k D^(2(k-1))
                                  (u exp(kappa))^k <= 1/2.   (2)

These are feasible because e->0 and the graph degree is fixed. Distance delta(v)=d_G(v,b) is in the true full native cube graph, not in each punctured subset W, so the triangle inequality is available for every induced-domain ratio below. We show by induction over |W|:

    |R_zeta(W,v)-R_0(W,v)| <= 4u exp[-kappa delta(v)].     (3)

Use precisely the original polymer recursion,

    R_zeta(W,v)=1+sum_(P connected subset W, v in P)
                 z_zeta(P) Z_zeta(W-N[P])/Z_zeta(W-v),

where N[P] is the closed neighborhood in W. The quotient in each term is the product of inverse smaller-domain ratios obtained by deleting the other vertices of N[P] from W-v one after another. All the corresponding smaller domains have been covered by induction. Let k=|P| and m<= (D+1) k be the number of these deleted vertices. By (1) each inverse ratio has modulus at most 2.

There are two genuine differences between the zeta and zero recursions. The direct activity difference is zero unless P contains b, which requires k>=delta(v)+1. The connected-set count <=D^(2(k-1)) and the quotient upper 2^m therefore bound this total difference by

    sum_(k>=delta(v)+1) D^(2(k-1)) u^k
              <= 2u exp[-kappa delta(v)].

For the indirect difference keep z(P) and subtract the two quotient products. For any smaller ratio |R|,|R'|>=1/2, the inverse difference is <=4|R-R'|. Telescoping its product of m factors gives a bound 2^(m+1) times the sum of the smaller-ratio differences. Each deleted vertex w in N[P] is at graph distance at most k from v because P is connected and contains v. Hence delta(w)>=delta(v)-k. The induction hypothesis bounds those m differences by 4u exp(kappa k) exp[-kappa delta(v)] each. Summing the connected polymers, the total indirect change is bounded by

    4u exp[-kappa delta(v)] *
      [2(D+1) sum_(k>=1) k D^(2(k-1))
                                      (u exp(kappa))^k]
    <= 2u exp[-kappa delta(v)]

by (2). The two contributions prove (3), including ratios on arbitrary domains with holes. This argument uses complex modulus and actual finite partition polynomials throughout. It is not a response derived by treating signed amplitudes as a Gibbs probability distribution.

## 3. Actual connected nonvacuum source--target amplitude

Now use the exact logarithmic source derivative in the target-deformed original polynomial,

    F_A(zeta) =
       (partial_xi Z(xi,zeta) at xi=0)/Z(0,zeta)
       = sum_(P containing a) [z_A(P)+zeta z_AB(P)]
                       Z_zeta(Lambda-N[P])/Z_zeta(Lambda).    (4)

This equality follows by selecting the unique connected defect component that can carry the source mark (different allowed polymers cannot both contain a) and summing all remaining compatible components. The coefficient z_AB vanishes unless P also contains b. Equation (4) retains the exact physical boundary amplitude, not a marked probability. It is analytic in the chosen complex disk by (1).

Compare F_A(zeta) with F_A(0) exactly as in the ratio proof. In the direct difference P must contain both a and b, so k>=d(a,b)+1. The quotient is obtained by deleting every vertex of N[P] from Lambda, again at most (D+1)k and each inverse ratio <=2. Thus the direct difference is bounded by 2u exp[-kappa d(a,b)]. For the indirect difference, |z_A(P)|<=e^k; subtract the two quotient products and use (3) at every removed vertex w∈N[P]. Its distance to b is at least d(a,b)-k. The same geometric-series coefficient C_kappa(e) therefore makes the indirect difference at most 2u exp[-kappa d(a,b)]. Consequently

    sup_(|zeta|<=1)|F_A(zeta)-F_A(0)|
                          <=4u exp[-kappa d(a,b)].

Cauchy's elementary derivative estimate on the radius-1/2 disk (where the analytic denominators are nonzero by (1)) gives

    |F_A'(0)| <=8u exp[-kappa d(a,b)].

But differentiating the actual bilinear exterior amplitude polynomial shows exactly

    F_A'(0) = Z_AB/Z - (Z_A/Z)(Z_B/Z).

We obtain the physical connected exterior response inequality

    | Z_AB/Z - (Z_A/Z)(Z_B/Z) |
                           <= 8u exp[-kappa d(a,b)].         (5)

This is a pressure-normalized actual amplitude comparison using the independently proved complete original positive vacuum-exterior scalar denominator, not a ratio to the nominal high-spin product. The subtraction removes the disconnected source and target excitation contributions, which need not separately vanish. The true spin-network excitations are not inserted as observations on an interior cut, and every original h, ordinary, radial and shape history is still fully unmeasured. Equation (5) is uniform in all four primitive extents, arbitrary positions of the two specified exterior facets, and these normalized legal localized exterior states in the controlled large-|gamma| regime. At fixed large |gamma| it states a finite screening length in primitive-cell adjacency distance for actual connected nonvacuum response. For example two corner facets separated by an order-n primitive distance have exponentially suppressed connected response as the fixed physical four-volume is refined. Without a calibrated physical transfer time or nondegenerate geometric vacuum, this is not itself a numerical continuum matter mass gap. No positive probability or density matrix has been inferred from a signed-normalized boundary amplitude.

## Verification

NativeLargeGammaBoundaryScreening.lean supplies the finite influence-budget and connected-distance guards. The actual gauge-invariant facet state construction, exact marked defect factorization, complex analytic ratio induction and correlated boundary response identities above are independent analytical deductions from the already audited NativeLargeGammaBulkPressure uniform norm-small original tensor phase. This is a distinct nonvacuum exterior result; no duplicate vacuum-pressure proof or conventional-gamma extrapolation is assumed.