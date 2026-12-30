[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual whole growing-h pressure decays: physical difference shells, complete spin/tag space, and a sharper coherent-source output bound

For the ordinary unfrozen Lorentzian EPRL 24-cell transfer T_h in the project's physical face and tag normalization, assume ALL 24 actual equatorial dimensions are comparable to J, i.e. cJ <= d_(h_t) <= CJ with fixed 0<c<C. There is NO hypothesis that adjacent equator colors differ, or that the input/output slice labels or fourteen radial spins are bounded by a multiple of J. For every fixed epsilon>0,

    rho_h = ||T_h|| <= C_epsilon J^(-9/2+epsilon) (1+log J)^B.       (1)

This is an upper bound on the COMPLETE ordinary transfer acting on the actual full countable direct sum of all physical cap spin and invariant-tag spaces. It applies both to the true matched/reflected causal regular family and to the separated family, and improves the earlier matched J^(13/6+epsilon) and separated J^(-1/288) bounds. It uses the same complete Lorentzian EPRL noncompact integration estimates; no virtual-spin or radial cutoff, new regulator, probabilistic substitution, approximated matrix or choice of a preferred geometric branch enters (1).

There is also a stronger output norm upper for the actual fixed normalized regular geometric LS product source X (any compact strictly nondegenerate closed source patch with all its incident spins macro, including bounded rounding). Uniformly on that patch,

    ||T_h X|| <= C_epsilon J^(-451/18+epsilon) (1+log J)^B.        (2)

The right hand side controls ALL physical outgoing colors and ALL their shapes, without measuring any intermediate labels. The exponent 451/18 is about 25.06. The previous full fixed-source result was J^(-20+epsilon). The new key information is NOT a new geometric encoding: the exact same physical pair-spin differences that improve the integrated root bound also limit the number of spin labels in a genuine difference shell. The previous comparison lost this gain by counting an entire macro interval even when actual slice color approached an equator color unusually closely. It can be recovered without altering the underlying transfer.

## 1. Actual difference shells and their physical row/column counts

Write d_j=2j+1 and H=log2 J. Use nonnegative dyadic logarithms of the actual dimensions for the input slice colors m_e, output n_e and radial colors r_v, as in full-separated-equator-spectral-pressure.md. For an incidence of an actual link triangle t and its edge e, define the additional two nonnegative dyadic logs

    dm_(t,e) = floor(log2(1+|d_(m_e)-d_(h_t)|)),
    dn_(t,e) = floor(log2(1+|d_(n_e)-d_(h_t)|)).

These really are SHARED slice colors at the two actual triangle incidences of e, rather than independently chosen copies of m or n. We keep both genuine difference logs, corresponding to their two possibly different equator labels. All physical quantities are indexed by their physical triangle/radial/slice data. Floors and all comparisons involving H incur only uniform bounded additive errors; all following linear log bounds are understood in that sense. There are three inputs and three outputs at each actual triangle.

First fix one dyadic shell of EACH physical independent radial, input slice and output slice dimension, and of every actual dm,dn incidence. All shell labels are finite sets. For a FIXED incoming color list and a FIXED physical radial tuple in the prescribed radial shells, admissible outgoing labels at e=(v,w) satisfy the usual four-leg side-tet polygon inequality |j_n-j_m|<=j_rv+j_rw. Their number in the n color shell is at most a constant times

    exp2(g_n(e)),    g_n(e) = min(n_e, max(r_v,r_w), dn_(t,e), dn_(t',e)),

where t,t' are the two real adjacent link triangles. Indeed the dyadic dimension interval itself has O(2^n) allowed integer dimensions; the side polygon permits an interval of width O(2^max(r_v,r_w)); a dyadic shell of the difference from a FIXED equator dimension is contained in TWO intervals of total length O(2^dn). Intersect these genuine restrictions; their count is no larger than the least bound. Likewise for fixed outgoing labels the number of possible incoming labels is bounded by the same expression g_m(e)=min(m_e,max(r_v,r_w),dm_(t,e),dm_(t',e)). The dyadic shell distances are from fixed actual h_t, not a free variable that could itself be summed or shifted with the opposite cap label.

We may use these independent upper counts edge by edge even though true admissible cap tuples have further constraints, since dropping constraints only increases an upper count. Within the FIXED shell, a signed block matrix T_(shell,r) has entries that are genuine operators from all invariant tags of its input color block to all tags of its output color block. The full all-tag local bounds imply a uniform bound on each such block norm depending only on the shell logs (and fixed h), not the individual labels or color multiplicity. Use ordinary operator-valued Schur: its norm is at most the geometric mean of the row and column sums of block norms. Thus the symmetric color-count cost is EXACTLY (sum_e [g_m(e)+g_n(e)])/2 for this shell estimate. This replaces the old global weighted Schur comparison where the counts were based only on the color and radial dimension, and NO cancellation of an invalid global weight ratio with the new counts is attempted. For a fixed source X instead there is exactly one incoming vector and no incoming color count, so g_m=0 and use the square root of the outgoing count. The outgoing states are orthogonal between distinct physical color blocks, which justifies this single-column bound.

## 2. Actual root spin lower from the SAME difference exponent

At each original K5 vertex use its physical normalized glued tag all-five-tag 2|3 flattening and side DAG ordering from full-macro-area-window-operator-bound.md. In the matching where the smaller two-tag side is A and side i, the possible roots on the other three-tag side are B and the two remaining side sites. If root is cap B, its actual pair containing the equator spin h and the slice spin n_i has every intermediate recoupling spin s >= |h-n_i|, by the ordinary compact fusion triangle inequality. Its normalized root matrix for each irreducible s block has the exact 1/sqrt(d_s) factor. Hence the operator gains at least dn_i/2 in its negative dyadic log exponent. This holds equally when n_i is equal, nearly equal, much smaller or much larger than h: d_s>=1+|d_n-d_h|. No flag or assumption of macroscopically separated colors is imposed. The other cap orientation analogously gives dm_i/2. For roots at any other actual site, retain the preceding positive and negative root-spoke log difference constraints (the genuine triangle dimension gain).

More explicitly label the five sites by 0=A,1=B and 2,3,4 for the sides opposite the three link ranks. For a choice a of the cap on the two-tag side and i of its side partner, let P=[a,i+2] be that matching pair, root v be any of the three other sites, and Q be the remaining pair of sites. Put y_ab for the corresponding actual K5 edge log d. The negative base exponent is

    B = (sum of the six nonroot K4 edge logs + y_P + y_Q)/2.

Every such integrated operator bound gives D_i^a>=B+(x-y)/2 and >=B+(y-x)/2 for either paired root spoke log x,y. When v=1-a, also

    D_i^0 >= B+dn_i/2,     D_i^1 >= B+dm_i/2.

This is exactly the old 2|3 estimate with its true root spin block, now using the actual difference scale. It is valid for correlated invariant tags as the earlier all-tag proof used orthogonality of those root s blocks, not choice of an arbitrary worst root tag separately. All local estimates preserve the logarithmic weight in maximal actual spin and the fully restored true noncompact star tail. All source/sink costs are still the exact side-tag-rank reordering D_i^a - t_i/2<=F^a with t_i <= min(m_i,n_i,r_j,r_k), the other two radial spins on that side. The exact average over the actual 24 translated DAG orders therefore gives

    G = [3(D_1^0+D_1^1)+5(D_2^0+D_2^1)+3(D_3^0+D_3^1)+F^0+F^1]/24 .

This controls the entire signed band tensor map on the genuine ALL cap tag Hilbert spaces. The full local physical cost, with symmetric color counts from section 1, is

    C = r_1/3+r_2/2+r_3/3 + sum_i (m_i+n_i+g_mi+g_ni)/4.

At each cell the true radial order gives g_mi<=min(m_i,max(r_j,r_k)), similarly n; additionally g_mi<=dm_i, g_ni<=dn_i by the real shell count. The underlying graph incidence and face weighting are unchanged. In particular summing r coefficients over actual triangles gives exactly TWO log dimensions per actual radial color (its physical face factor and its dyadic number of labels), while the m,n terms give the ordinary exterior half-face factors and the row/column count above. We have not inserted a new tag multiplicity or a separate spin count for the difference variables.

## 3. Exact local full-pressure inequality with all arbitrary physical scales

For the local 33 variables [r1,r2,r3,m1,m2,m3,n1,n2,n3,H,t1,t2,t3,gm1,gm2,gm3,gn1,gn2,gn3,D^0_1,D^0_2,D^0_3,D^1_1,D^1_2,D^1_3,F^0,F^1,dm1,dm2,dm3,dn1,dn2,dn3], all nonnegative, use precisely the just enumerated physical local constraints. Also for each actual slice dimension d_x and its associated difference log delta we have the exhaustive real dichotomy

    (a) H+O(1)=x,   or
    (b) delta>=H-O(1) and delta>=x-O(1).                      (3)

Indeed if the actual d_x is within factor two of its fixed actual h dimension, its dyadic log is H+O(1). Otherwise |d_x-d_h|>=max(d_x,d_h)/2. Every physical state lands in some branch of this dichotomy. Branch (a) imposes no artificial requirement that the difference itself be small. Branch (b) imposes both valid lower bounds on that actual difference. We do not demand that separate branches be realizable independently across edges and caps; since we prove a bound for every local branch, any physical sharing only restricts the choices further.

The actual exact finite Farkas calculation gives

    G-C >= 3H/16.                                             (4)

The proof requires just SIX leaf certificates, not all 384 binary/order combinations. Radial orders reduce by the actual rank-one/rank-three reflection to three representatives. Each uses only ONE actual cap-spin comparison (3); the resulting binary trees cover the whole order case. All other difference and color variables remain unrestricted, and all 33 coordinates of every exact nonnegative rational linear combination are independently replayed. In particular the proof does not sample spin labels or evaluate a noncompact integration numerically. The physical inequalities are valid up to bounded log errors; the finite fixed multipliers in these exact certificates imply (4) with a uniform O(1) error in its exponent, absorbed into the multiplicative constants.

For transparency, even the unbranched relaxation already has a strict positive 7H/48 margin. The stronger (4) uses the actual difference dichotomy. This strict margin works for ANY actual equality graph of comparable h: no adjacency-separation assumption, no preferred orientation pattern, and no global h matching restriction is needed. It exploits a genuine spin-count reduction in low-difference shells together with the true root gain in high-difference shells.

## 4. Summation of the entire unbounded physical space, not just a norm of one shell

Now fix a full collection of actual input/output/radial and difference shells. At any fixed physical radial tuple the ordinary all-tag bounds control the matrix block norms after summing/contracting EVERY internal side tag in the original signed order. Only after this step do we take their norms and use the finite shell Schur estimate in section 1. Sum the radial tuple dimension weights and number of radial labels within these finite bins. The exponent ledger is exactly the sum over the 24 cells of G-C just stated, so by (4) it is at least (9/2)H. This uniform shell upper alone would not justify summing an infinite number of shell assignments.

To restore all those shells rigorously use the already independently exact unflagged coercivity inequality (C) of full-separated-equator-spectral-pressure.md. Its G_old uses fewer root inequalities and its C_old had the old larger possible label counts. Since our new D/F have all the old unflagged allowable gains and our new true count g is no larger than the old color/radial count, it gives in our exact ledger too

    global G-C >= -5H + (1/216) sum_(true cell incidences) |x-H|,

where x runs over the NINE genuine ordinary m,n,r logs per cell. Choose theta=min(1/2,2 epsilon/19)>0 and average this independent bound with the new 9H/2. Then

    global G-C >= (9/2-epsilon)H
                + (theta/216) sum_(true cell incidences) |x-H|.

Every m,n,r variable occurs at least twice (radials four or six times). Thus summing over its arbitrary nonnegative integer dyadic log is controlled geometrically in its distance from H. For fixed ordinary color logs, the difference logs, which are not new independently physical spins, are bounded above by H+max deviations+O(1), since 1+|d_x-d_h|<=1+d_x+d_h. The number of difference-shell assignments is consequently bounded by a fixed polynomial (at most 144 such indices) in H and the total ordinary log deviations. The noncompact local log factors are another fixed polynomial there. The geometric summation absorbs all deviation powers and leaves a fixed polynomial of 1+H. This proves the sum of full shell operator norms is finite with overall bound (1).

Every physical matrix block of the original T_h is obtained by the exhausted radial and shell decomposition just used: the actual input/output color lists have a unique set of ordinary and difference bins, and all possible true radial tuples are covered. For finite-support input and output, the original matrix elements therefore agree with the norm-convergent sum of these operators, by the previously proven original absolute fixed-color radial contraction; on the full Hilbert space they agree by density and boundedness. No modified measured transfer is being substituted for T_h; its full powers are still the true ordinary unmeasured gluing. The original sharp bivalent lower on the matched family remains rho_h>=c_gamma J^-48. The new upper is of smaller magnitude than any previously established whole bound, but there is still a substantial exponent gap to that genuine lower.

## 5. Strong actual coherent-root gain regardless of equality of spin labels

Here is a distinct compact-representation step needed for (2). Consider any regular closed four-normal coherent LS source tetra from the source patch, with all spins of order J. Its actual four unit area directions are noncollinear pairwise (no two faces of a strictly nondegenerate Euclidean intrinsic tetra can have parallel face planes). On a compact strictly regular patch, the angular separation from parallel AND antiparallel is uniform. Choose ANY of the three possible pairs of two-face splittings of its invariant tag. For a single pair of raw coherent spin vectors v1 in V_(j1) and v2 in V_(j2), let P_s denote the ordinary orthogonal total pair-spin projection to V_s. Rotate so v1 is the highest magnetic vector. The component probabilities of v2 in that same axis are the binomial law for 2j2 independent spin halves; the parameter is bounded away from zero and one by this true geometric angle margin. Its maximum point mass is at most C J^-1/2, by the standard elementary uniform binomial upper (e.g. the factorial/Stirling bound). Different second-leg magnetic values have different total magnetic eigenvalues; P_s commutes with total magnetic component, so their cross terms vanish. Since the compact representation has exactly one copy of V_s in V_(j1) tensor V_(j2), Schur's lemma applied to its ordinary partial trace gives

    Tr_(V_j2) P_s = (d_s/d_(j1)) I_(V_j1).

This identity follows from true compact invariance and trace d_s. Thus the actual raw pair spin probability obeys

    p_s = <v1 tensor v2, P_s(v1 tensor v2)>
        <= (max binomial mass) * d_s/d_(j1) <= C J^-1/2,       (5)

uniformly in every allowed s (including small s), since d_s<=d1+d2. The same bound holds for the other pair's raw probability q_s.

For the projected four-leg invariant, its normalized recoupling coefficient c_s is the overlap of the raw two pair vectors with the normalized unique singlet pairing on V_s tensor V_s, divided by the raw invariant-projected norm. Before division that overlap's squared modulus is <= p_s q_s/d_s by the exact normalized singlet matrix 1/sqrt(d_s) times a unitary dual. The closure Gaussian gives the projected raw squared norm >= c J^-3/2 on the actual nondegenerate normalized coherent source patch (as previously established for the fixed regular LS closure). For actual large s>=c0 J, (5) therefore gives

    |c_s|² <= C J^(3/2) * J^-1 / d_s <= C J^-1/2.

For small s<c0 J use instead the actual resultant-spin Hoeffding estimate of fixed-coherent-source-pressure.md. Its hypothesis holds uniformly because any two actual noncollinear positive face normals have |j1 n1+j2 n2|>=cJ; their raw lower-total-spin tail is exponentially small. Projection commutes with the pair Casimir and normalization only costs a polynomial. Thus the potentially small d_s factors are harmless. As the normalized root invariant flattening is an orthogonal direct sum of c_s times unitary blocks divided by sqrt(d_s), we have the sharp-form uniform bound

    ||R||op = max_s |c_s|/sqrt(d_s) <= C J^-3/4.              (6)

This is stronger than a mere large pair-spin lower (which gave J^-1/2). We use it at each true source cap in every root matching, with no equation of that source's equatorial and slice labels or modified normalization. The derivation applies to every product of actual normalized coherent source tetra tags on the regular compact patch, not arbitrary entangled cap tags.

## 6. Fixed-source all-shell estimate and true long-band consequences

At every cell in the physical input product, source color m_i=H+O(1), and since there is only that one fixed source we take g_mi=0 exactly. Whenever root is the fixed source A, the ordinary integrated root bound is now D_i^1>=B+3H/4 by (6), in addition to all ordinary valid constraints from section 2. If the source cap is on the other side of the 2|3 partition, inserting its fixed unit vector is just a contraction; use the complete all-tag output and side bound as before. The side frontier cannot entangle an unprocessed external source vector with other indices because the entire prepared input is its actual product. Thus the same signed topological band contraction and source/sink side-rank bounds apply to the fixed-source operator while controlling all side and output tag entanglement.

With those TRUE additional constraints the exact local 33-column certificate now gives

    G-C >= 451H/432,                                         (7)

with 11 verified leaf certificates across the same three radial-order representatives. It uses (3) only for the actual arbitrary outgoing colors. The real source root rows from (6) are added explicitly; the source conditions m_i=H and g_mi=0 are included as exact signed equality rows after ignoring uniformly bounded log errors. The fixed input m_i actual difference may vary but is never assumed zero. With the one-column full output norm count of section 1, (7) sums globally to 451H/18. The previous unflagged coercivity with fixed input is again valid since the true count is only smaller and the true root gains stronger. A convex blend with sufficiently small fixed epsilon, exactly as section 4, restores all independently unbounded radial and output label shells, including their actual unrestricted shape spaces. This proves (2).

On the actual matched reflected causal geometry family of causal-mirror-full-asymptotic.md the complete ordinary sharply evaluated geometric cross amplitude is Theta(J^-141) at its specified fixed gamma and actual source and target, while the true full radius lower is c J^-48 in the same h. No additional measurement of radial or shape data was present in that amplitude. With S=T_h/rho_h, the genuine one-step normalized overlap r=|<Y,S X>| consequently satisfies

    c_epsilon J^(-273/2-epsilon)/(1+log J)^B <= r <= C J^-93.

This improves the earlier guaranteed relative floor J^(-859/6-epsilon) but is still very small. On the whole actual operator, for any k>=1 and fixed unit regularly prepared source X,

    ||S^k X|| <= C_epsilon J^(-451/18+epsilon) polylog(J) / rho_h,

and for the genuine full spectral projection E_q onto |lambda(T_h)| >= q rho_h with 0<q<=1,

    ||E_q X||² <= C_epsilon q^-2 J^(-451/9+2epsilon)
                   polylog(J)^2 / rho_h².

These follow directly from contraction of the actual S and the spectral theorem. They are not powers of a selected geometric block. A nonvanishing normalized response or a fixed positive principal occupancy for such regular geometric rays forces the true rho_h to be at most order J^(-451/18+epsilon) polylog. If actual rho_h decays slower, those responses and occupations vanish. This is sharper than the previous conditional J^-20 threshold; it still does NOT decide principal occupancy since the same matched family's true rho_h lower is only J^-48. Likewise even unmeasured depth self-return satisfies <X,S^(2k)X> >= r^(2k) by the scalar positive spectral measure and Jensen, without requiring a positive operator T_h. The already established ordinary unmeasured odd-depth cross window from unmeasured-cross-depth-window.md can now use the improved explicit r floor in its degree selection. Nothing here infers a uniform continuum time or geometric top-spectrum dominance from a rare fixed mesh response.

## 7. Exact reproducibility and scope

difference-shell-pressure-replay.py reconstructs the 33 physical-coordinate inequality rows, the source-only true root rows, and the exhaustive adaptive comparison trees. It independently checks all 17 rational Farkas leaves (6 whole and 11 source), every branch history, positivity of coefficients, the exact source equality rows and each of all 33 signed coordinates. It does not import or run an optimizer. The associated JSON records the full exact witnesses and finite integer rows. The native DifferenceShellPressureRows and DifferenceShellPressureCertificate modules check all static packed integer equalities, a proven no-carry bound, the exact global exponents and relative exponent ledger. The noncompact integrated all-tag estimates, actual ordinary side-DAG contraction, binomial/Clebsch root bound, physical-shell Schur and unbounded summation are explicit analytical arguments; their entire Lorentz representation implementation is not claimed kernel-formalized merely by these arithmetic certificates.
