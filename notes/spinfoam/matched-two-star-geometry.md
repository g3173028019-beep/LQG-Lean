[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two independent genuine macro-area/angle deformations in the original reflected EPRL band

Work at the SAME pointwise-mirror comparable matched growing h family and original Lorentzian EPRL amplitude as MatchedSpinOneDecoration. No new triangulation, physical normalization, or intermediate projection is introduced. We construct two spatially distinct slice-area/flux-angle changes that may each be of fixed microscopic spin or of order J; their actual selected shared Kraus coefficient matrix factors into these two true local physical contributions. This supplies explicit positive transitions between all four combined nonregular macro geometries, including simultaneous changes and an actual one-band transfer of a macroscopic deformation from one star to the other. The lower is for the original full amplitude, not a substituted four-state dynamics.

## 1. Two actual disjoint seam stars and four physical cap preparations

Use the real rank-one mirror-fixed seam vertices x=4 and x'=8 of the known pointwise mirror cut. Their rank-one/rank-two incident slice-edge sets are

    D_4={(4,5),(4,6),(4,12)},
    D_8={(8,9),(8,10),(8,12)}.

Each contains one actual common seam edge and two reflected interior edges. They have no common edge, and their affected sets of six link triangles are disjoint: the rank-one vertex of a flag is unique. The two stars may share a rank-two vertex but never an affected tetrahedron, so both physical local modifications remain trivalent rather than invoking an unknown four-leg locally modified shape.

Choose integer l_4,l_8>=1, either fixed 1 or comparable to J with 0<l_x<2 a_e uniformly with strict positive margin on all six affected genuine matched spins a_e. This is possible on the fixed comparable h family: choose l_x as integer rounding of a fixed sufficiently small positive multiple of J relative to the minimum of the twelve a_e/J, and all a_e and l_x then form strict triples (a_e,a_e,l_x) with uniform triangle margins comparable to J. Different stars can choose different constants of proportionality.

For each binary pair g=(g_4,g_8), prepare the true unit ordinary cap X_g by starting from the unique bivalent matching cap X_00, maintaining all twelve matching spin labels a_e and assigning l_x to the three edges in D_x if g_x=1, zero otherwise. All other slice faces remain as before. Every true cap tetra is either the ordinary unique bivalent (a_e,a_e,0,0), or the unique trivalent (a_e,a_e,l_x,0) if its star is active. The actual SU2 triangle and integer parity guarantee these normalized tags exist. Reflection invariance holds at each star independently, so for the actual mirror half algebra each cap is a genuine PSD rank-one tuple X_g=|v_g><v_g|. The four states are orthonormal full physical Hilbert vectors because their actual color lists differ. No regular LS source approximation is invoked.

At face-spin readout the two actual area observables

    Area_x = sum_(e in D_x) sqrt(j_e(j_e+1))

(with the ordinary common area prefactor if desired) have exact values 0 or 3 sqrt(l_x(l_x+1)) on X_g. These commute as distinct genuine color-area operators; on a mirrored half preparation the same total area is twice its interior decorated-edge area plus its one actual seam edge area. At each affected tetra the high pair flux dot has the exact eigenvalue

    J_h dot J_matching = -a_e(a_e+1)+l_x(l_x+1)/2,

by the true compact Gauss constraint. Thus at macro l_x~J the new genuine area is order J, and the normalized high-pair angle cosine moves a definite O(1) amount from its bivalent value -1. Both are physical nonregular (trivalent, zero four-face volume) geometries, not arbitrary encoded degree-of-freedom labels and not claimed to be smooth nondegenerate Regge boundary packets.

## 2. Exact shared-radial datum for EVERY pair of these four geometries

For incoming alpha and outgoing beta in these four states, call a star active if either endpoint bit is one. Choose the following actual shared cut radial values:

    r_x = l_x if alpha_x != beta_x, else 0, for x=4,8;
    all other true seam radials =0.

Fix the associated unique seam side tags. The real unmatched zero/zero slice edges are exactly the original unmatched graph with the active D_x stars removed. For every active subset (none, either, both), this graph has one connected component containing all true vertices except the active isolated x; each active x is a shared seam vertex. In EACH half all nonactive vertices are connected by those actual zero edges to the fixed zero cut vertices. Thus compact Gauss at the real bivalent zero/zero side tets fixes every nonshared interior radial to zero, and any isolated active radial is already fixed by the shared datum. This is exact graph incidence, verified for all four cases, not a radial cutoff inserted in a full transfer. In particular there are no additional coherent inner radial values at the chosen shared datum of the actual Kraus coefficient A_(t,s,xi).

At an unchanged, inactive star the corresponding true vertices are as in the bivalent cap's r=0 triangle. At an active star there are exactly three possibilities:
* alpha_x=0,beta_x=1: active side tetra has labels (0,l_x,l_x,0), bivalent; matching side through x has (a_e,a_e,l_x,0), trivalent; outgoing cap is trivalent and incoming cap bivalent. The local graph is the original positive theta with two lateral paths a_e,l_x and direct a_e.
* alpha_x=1,beta_x=0 is its reversed counterpart, same local magnitude.
* alpha_x=beta_x=1: radial at x=0. Active unmatched side has (l_x,l_x,0,0), bivalent, matched side (a_e,a_e,0,0), bivalent; both cap tags are trivalent. This time the cap nodes themselves are the two theta hubs, once again the same actual theta Q(a_e,l_x,0;a_e), with its high direct wedge h, its two active normalized bivalent paths and all original vacuum factors.

At all unrelated cells and sides every previous unchanged ordinary normalized cup remains. Because the two affected triangle sets are disjoint, there is no overlap producing a new uncontrolled 4-valent theta; all nonshared internal side tags along this chosen actual route are unique. The original matched seam labels are unchanged under all four area patterns, hence their actual parity rephase F is the same. Phases of each selected local vertex are harmless in the exact modulus square.

By the actual pointwise mirror CP representation,

    <X_beta,Phi X_alpha>
      = sum_xi |<v_beta,A_(t,s,xi) v_alpha>|²,

where each A includes all coherent internal half labels for that shared xi. Since at our chosen shared xi all those nonshared labels/tags are forced, its actual term is the product of the complete local integrated scalar magnitudes with the true ordinary weights. This is a legitimate actual term of a genuine positive Kraus square, not selection of a general arbitrary interior radial term. Other shared histories remain present, including every noncompact group integral in every vertex.

## 3. Exact selected physical matrix factorization and a pressure comparison

Write U_t=U_(a_e(t)) for the true bivalent large-spin triangle magnitude of cell t, Q_x,t=Q(a_e(t),l_x,0;a_e(t)) for the true positive theta magnitude in its active star. Define the positive numbers

    B0 = (prod_(matched e) d_(a_e)) prod_(24 cells t) U_t,
    R_x = prod_(six cells t containing x) (Q_x,t/U_t),
    d_x=2l_x+1.

Here B0 is precisely the actual full-radial-zero bivalent coefficient contribution (not its whole pressure), and B0~c J^-48. Each ratio uses the same genuine a_e, orientations, face convention and fixed gamma.

For a given star its three actual exterior slice faces occur once in the ordinary full weight sqrt(w(m)w(n)). They contribute d_x^(3(alpha_x+beta_x)/2). Its one actual radial face contributes d_x if and only if the bit changes. If either bit is one its six vertex factors change from U_t to Q_x,t. Thus the selected actual shared Kraus coefficient in the ORIGINAL physical normalization is exactly

    M_sel(beta,alpha)= B0 K_4(beta_4,alpha_4) K_8(beta_8,alpha_8),
    K_x = [[1, d_x^(5/2) R_x],
           [d_x^(5/2) R_x, d_x³ R_x]].

In particular the entire original CP scalar satisfies

    <X_beta,Phi X_alpha> >= B0 K_4(beta_4,alpha_4) K_8(beta_8,alpha_8)
                                                               (1)

entry by entry for these true positive inputs and targets. This is an explicit physical factorization of ONE ACTUAL selected term for each pair (allowed shared datum depends on that pair). It is NOT an operator Loewner bound on the full Hilbert transfer, NOT a proof that only these four states are dynamically accessible, and NOT an insertion of these four states or the selected term between layers.

As a constructive raw pressure comparator, take the two strictly positive top vectors of the concrete positive-entry real symmetric K_x matrices and their normalized tensor product as nonnegative coefficients on the four genuine positive preparations. Their exact full Hilbert Rayleigh pairing is bounded below entrywise by (1). Thus

    rho_h >= B0 lambda_+(K_4) lambda_+(K_8).

This is a true variational lower on the whole uncut pressure, using both disjoint local physical deformations simultaneously. It is not computed solely from a diagonal entry. For fixed l_4=l_8=1 the previous fixed-small-leg booster asymptotic and Q lower in MatchedSpinOneDecoration give R_x>=c_x>0, and hence a genuine uniform positive coefficient enhancement relative to the actual radial-zero B0 comparison. To compare also to the full bivalent self b_h=Theta(J^-48), let g_10,g_01,g_11 be the ACTUAL cross coefficients from X_00 to each alternative. Each is >=c J^-48 by (1), so all are comparable from below to b_h. All actual cross/diagonal elements on the four positive preparations are nonnegative by CP. Setting r=(sum_of_three g_v²)^(1/2), their positive normalized mixture with coefficients g_v/r has exact coupling r to X_00 and nonnegative diagonal. Therefore the true ordinary full norm obeys

    rho_h >= (b_h+sqrt(b_h²+4 r²))/2 >= (1+kappa_2) b_h

for fixed kappa_2>0 uniform in this matched family. This is the full pressure comparison with all three independently distinguishable genuine area/angle preparations; not a claim that the full principal state has equal occupation of them.

## 4. Positive macroscopic nonregular deformation transport on the ORIGINAL relative pressure scale

For l_x comparable to J with the true strict spin-triangle margins chosen above, the already proved genuine whole-theta Gram lower gives Q(a,l_x,0;a)>=c J^-5 at fixed finite real gamma, while U_a<=C J^-5/2 by its sharp noncompact amplitude. Consequently R_x>=c J^-15.

If a star is on at both endpoints, its selected factor is >=c J^-12. If it is toggled, its selected factor is >=c J^(-25/2). Inactive at both endpoints costs no new power. For the actual pair alpha,beta with u stars active at both ends, v stars toggled, (1) thus proves the ordinary full cross lower

    <X_beta,T_h X_alpha> >= c J^(-48-12u-(25/2)v).           (2)

For instance the two genuine spatially disjoint macro area deformations can be simultaneously added (00->11), removed (11->00), or transported between the two actual stars (10->01 or its reverse): in each case u=0, v=2 and the genuine entire full scalar is >=c J^-73. There was no sequential local geometry projection or separately selected intermediate path in this full single-band element. The actual macro area and angle changes are as described in section 1, and can choose different positive ratios l_4/J,l_8/J.

With the new verified full high-h pressure upper rho_h<=C_epsilon J^-30+epsilon polylog, these same actual positive pairings in the FULL original relative pressure normalization S=T_h/rho_h satisfy

    <X_beta,S X_alpha> >= r(J)
        = c_epsilon J^(-18-12u-(25/2)v-epsilon)/polylog J.

For the double-toggle case this is a positive polynomial floor at relative J^-43-epsilon. It is therefore a genuine nonzero positive propagation of two separate observable macro area/angle changes in the original map, not an order-one claim and not claimed to be a smooth nondegenerate macro tetra geometry.

There is also a precise actual spectral/long-depth consequence independent of any unknown true gap. Both endpoints X have actual positive PSD reflection representation. For either one, ||S X||>=r(J), the true self spectral measure has second moment >=r(J)^2, its absolute cubic moment >=r(J)^3 by Jensen, and its signed third moment >=0 by complete positivity of the true S^3. Hence its positive cubic contribution is >=r(J)^3/2. On lambda<r(J)/2 the positive cubic contributes at most r(J)^3/8, so the genuine entire positive spectral projector onto lambda>=r(J)/2 has weight at least 3 r(J)^3/8. As a result for every actual integer depth pair the true adjacent even/odd self response obeys

    <X,(S^(2k)+S^(2k+1))/2 X> >= (3/16) r(J)^3 (r(J)/2)^(2k).

This uses the full unmeasured powers and allows arbitrary intermediate colors/shapes. It gives positive, though potentially tiny, all-depth ordinary relative returns for these actual expressly prepared geometric color modes. It does NOT assert that these particular rank-one states are pressure-top or carry a uniform principal overlap, and the lower need not survive as order one in a large-J,long-depth joint limit. The separate positive principal-state density and its area/flux detector correlations in principal-flux-geometry.md concern the true pressure mode, not these four special preparations. The stronger genuine pressure lower exponent and nondegenerate continuum metric connection remain open research targets.

## Verification

MatchedTwoStarGeometry.lean and matched-two-star-geometry-replay.py verify the explicit true mirror ranks, disjoint affected triangle sets, the exact four possible zero-edge routings on the whole link and on each half separately, and the cleared physical powers. The exact shared Kraus selection, factorization, actual pressure test, proper macro strict-theta lower and full Hilbert spectral relations are analytic consequences of the original graph and already proved real Lorentzian bounds, not a new spin-foam variant or a conditional projection-as-full construction.
