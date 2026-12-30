[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Whole Lorentzian EPRL pressure J^-7, improved true high-spin tails, and convergent ordinary cyclic amplitudes at depth 11

For the original full 24-cell Lorentzian EPRL band and any comparable growth of its actual 24 conserved equator dimensions in [cJ,CJ], at fixed real finite gamma, the true complete uncut operator satisfies for every epsilon>0

    rho_h=||T_h|| <= C_epsilon J^(-7+epsilon) (1+log J)^B.        (1)

This supersedes the J^(-9/2+epsilon) pressure result of difference-shell-pressure.md. In addition we obtain a substantially stronger high-spin tail at ALL arbitrary cap and radial scales, sharper than the earlier unflagged certificate and with a DECAYING J prefactor. At the same actual physical regulator as full-spin-hyperbolic-budget-spectral-cutoff.md put H=log2 J and S_m=sum_e(m_e-H)_+, S_n similarly, S_r=sum_x(r_x-H)_+. Let P_L retain ALL cap states with S_m<=L. Let T_(h,R) include all original terms with S_r<=R, and T_(h,L,R)=P_L T_(h,R) P_L. Then

    ||T_h-T_(h,L,R)|| <= C [J^(-29/8) (1+H+L)^B 2^(-3L/32)
                             + J^(-22/7) (1+H+R)^B 2^(-3R/14)] .   (2)

Consequently the complete actual singular values obey

    s_n(T_h) <= C J² n^(-3/32) (1+log(2+J+n))^B1.                (3)

For EACH fixed finite h, T_h is in Schatten p>32/3, replacing the prior p>36. In particular the real full physical cyclic band amplitude exists as the ordinary spin-regulated periodic trace limit at EVERY integer depth k>=11, not only depth k>=37. The corresponding normalized actual unrestricted powers at arbitrary simultaneously growing depth k=k(J) have explicit much smaller sufficient spin budgets below. No positivity assumption of every eigenvalue, full trace class at a single layer, extrapolation to continuum time, nor summation over all external h is made.

The new physical ingredient is the actual cross differences of slice and radial dimensions appearing in the true side-root EPRL flattening. Fixing the radial tuple limits actual slice counting by those same differences; fixing the incoming or outgoing slice labels in the whole shell Schur count simultaneously limits the number of radial labels. Both reductions can be used legitimately in ONE all-label estimate, rather than treating the genuine unmeasured radial spins as a measured cut at each layer.

## 1. New actual cross-difference shells and joint radial/color counting

Use all genuine physical logs m_e,n_e,r_v,H and actual equator differences dm_(t,e),dn_(t,e) of difference-shell-pressure.md. For EVERY actual physical link edge e=(v,w) add four dyadic shell labels

    c^m_(e,v)=floor(log2(1+|d_(m_e)-d_(r_v)|)),  c^m_(e,w) similarly,
    c^n_(e,v), c^n_(e,w) analogously.

These are differences between actual physical dimensions, not new independent spin labels. The two cells incident on e have exactly the same e,v,w variables. Each shell specifies all the genuine m,n,r log bins, all dm,dn equator comparison bins and all these new cross comparison bins. No physical radii or exact spins are fixed by such shell bookkeeping except that they lie within their specified finite integer bins.

At a FIXED genuine radial tuple and FIXED genuine input m, the true count bound for each possible outgoing label n_e is now

    g_n(e) = min(n_e, max(r_v,r_w), dn_(t,e),dn_(t',e), c^n_(e,v),c^n_(e,w)).

The additional bounds hold because the actual radial dimensions are fixed and each difference interval is the union of two intervals of total width O(2^c). All other bounds are exactly those previously proved. The analogous true incoming count g_m(e) holds when radial tuple and outgoing n are fixed. We do not treat each new cross difference as a separately summed physical label.

There is a second, genuinely different count gain. At FIXED input m in an entire prescribed shell, for radial vertex v every incident physical slice label m_e is fixed. Thus the number of possible radial dimensions in their prescribed shell and all cross difference shells is bounded by a constant times exp2(k_m(v)), where

    k_m(v)=min(r_v, min_(e incident on v) c^m_(e,v)).

Use the analogous k_n(v) at fixed output n. These are independent upper counts, so additional actual Gauss compatibility or cycle constraints can only reduce the combined count. For each fixed incoming m there are therefore at most O(exp2(sum_v k_m(v))) possible physical radial tuples; for EACH such tuple there are at most O(exp2(sum_e g_n(e))) possible outgoing color lists, with the uniform fixed shell logs. At fixed output n the corresponding bound uses sum k_n(v) and sum g_m(e).

The ordinary original operator block after summing all of its radial histories in this shell is an operator between genuine invariant cap tag spaces. For its norm we may take the triangle upper over those radial tuples, AFTER each tuple's actual signed finite side-tag contraction. This gives the above total row/column counts for the original FULL shell matrix, multiplying the uniform bound on each true radial block operator norm and its ordinary actual face weights. Applying the operator-valued Schur geometric mean only now, with row fixing incoming m and column fixing outgoing n, yields symmetric radial counting cost (sum_v(k_m+k_n))/2 and symmetric slice counting cost (sum_e(g_m+g_n))/2. The radial FACE WEIGHT still contributes sum_v r_v; it is not replaced by those new count logs. This uses no positivity of the individual inner histories, no hidden weighted-global-Schur cancellation and no assumption that an intermediate radial configuration is measured separately. It also does not double-count radial label numbers: their total row versus column count appears once under the Schur geometric mean.

For a fixed prepared coherent source X use the same argument with one incoming vector and g_m=0. For its one-column block, when an outgoing n is held fixed radial labels satisfy BOTH source and target difference constraints; using just k_n for an upper is valid, while the sum over all outgoing colors with source fixed uses k_m and g_n. Thus exactly the same symmetric radial count and source-only color count validly bound the full output Hilbert norm. A fixed source's phases and norm are not inferred from a vector of arbitrary independent matrix entries.

## 2. Real side-root pairing uses precisely the new cross differences

The ordinary all-tag integrated K5 amplitude and its exact 2|3 matching estimate are unchanged. Label sites A=0,B=1, and the other sites i+2 (i=0,1,2), corresponding to sides opposite the three link ranks. When a is the cap on the smaller side and i its matched partner, choose root from its three-tag complement. If root is the other cap 1-a, use its genuine equator-difference gain as in difference-shell-pressure.md. If the root is the actual side j+2 (j!=i), let k be the remaining rank. Its two pairs of edges in the actual root matching are EXACTLY

    (a,j+2) and (i+2,j+2);  (1-a,j+2) and (k+2,j+2),

with labels (slice_(a,j),r_k) and (slice_(1-a,j),r_i), respectively. These are the four actual physical legs of the side at edge opposite j; r_i and r_k are the two real radial vertices of that same edge. Their true compact intermediate spin obeys d_s>=1+|d_slice-d_radial| for EITHER paired pair. The integrated all-tag root orthogonality proof therefore gives for D_i^a BOTH genuine gains

    D_i^a >= B + c^(a)_(e_j,r_k)/2,
    D_i^a >= B + c^(1-a)_(e_j,r_i)/2,

where B is the usual actual matching base exponent, half the sum of the six nonroot K4 edge logs and the two paired edge logs. This is the identical triangle gain mechanism as the cap h cross difference; no assumption of shape rigidity or choice of favorable root tag is required. Retain all the old positive and negative root-spoke log-difference bounds as well.

The true all-tag ordered DAG local negative gain G is unchanged, including both end terms F and the real side rank t_i. The only difference in symmetric ledger C is that its radial count part now uses the stronger actual row/column counts. A genuine radial vertex of rank 1 or 3 occurs in six cells, rank 2 in four. Assign its one actual radial face factor and its half of each radial count equally among those genuine incidences. Thus the local physical cost is EXACTLY

    C = (r_1+(k_m1+k_n1)/2)/6
        +(r_2+(k_m2+k_n2)/2)/4
        +(r_3+(k_m3+k_n3)/2)/6
        +sum_i (m_i+n_i+g_mi+g_ni)/4.

At every actual occurrence km_i<=r_i and km_i<= the two cross m differences of the actual two triangle-edge incidences containing that vertex; analogously kn. The global k_m definition in section 1 includes all OTHER edges incident on that actual physical vertex too, so these local inequalities certainly hold for every real shell. Likewise g_mi is no larger than both of its actual cross differences, plus the previous color, radial and equator difference bounds. If all these extra comparison count gains were discarded (k_m=k_n=r), the radial part returns exactly the previous r1/3+r2/2+r3/3. No independently adjustable radial count is inserted across the multiple cells sharing a physical vertex.

## 3. Exact all-scale 51-coordinate local bounds, including strong coercive tails

The genuine logs now form 51 nonnegative variables: the previous 33 of difference-shell-pressure.md, twelve cross differences (2 cap directions times 3 actual slice edges times 2 true radial endpoints of that edge), then three km and three kn. Apply precisely the physical linear inequalities from sections 1 and 2, the ordinary side invariant ranks/row counts, and the six actual radial orders (three by rank-1/rank-3 reflection). At each local cell the following FOUR useful exact inequalities hold without ANY comparison branch, and their cap-exchanged counterparts:

    G-C >= (7/24) H;                                         (4a)

    G-C >= (29/192) H + (3/64) sum_i m_i;                     (4b)
    G-C >= (11/84) H + (3/56) sum_i r_i;                      (4c)
    G-C >= (10/69) H + (3/184) sum_i (m_i+n_i+r_i).           (4d)

These are 12 direct exact Farkas witnesses (3 radial-order representatives x 4 objectives); by actual cap exchange (4b) holds with n too. They are genuine unbounded-scale linear certificates, not numerical samples from a finite spin box. The constraints need no additional large/small dimension comparison branches at all. All actual cross-difference shells are allowed, and all 51 coefficients of each proof are checked exactly with rational arithmetic including nonnegative multipliers. All finite log inequalities hold up to uniform additive rounding errors, so these finite identities yield only harmless fixed O(1) exponent errors. No high scale changes the number or the values of the coefficients.

Summing (4a) over the 24 actual cells gives 7H. Summing (4b) over those true 2-occurrence slice edges gives (29/8)H+(3/32)sum_e m_e, hence at least (29/8)H+(3/32)S_m. Likewise with S_n. Using every true radial occurrence (four or six) for (4c) gives (22/7)H+(3/14)sum_v r_v, in particular (22/7)H+(3/14)S_r. Summing (4d) with every true ordinary log occurring at least twice gives (80/23)H+(3/92)sum of ALL independent ordinary m,n,r logs. It follows that one has simultaneously the whole-band margins

    G_band-C_band >= 7H,
    G_band-C_band >= (29/8)H + (3/32) max(S_m,S_n),
    G_band-C_band >= (22/7)H + (3/14) S_r,
    G_band-C_band >= (80/23)H +(3/92) M,                     (5)

where M is the maximum of ALL independent actual ordinary m,n,r logs. The last inequality is weaker than the available sum, but convenient for tail summation. All four bounds apply to the SAME complete actual shell estimate after ordinary physical radial and spin weighting.

## 4. Actual full norm and tail summation

At fixed independent ordinary dyadic log tuple and comparison bins, the absolute norm upper on that original full shell operator is the corresponding exp2(C_band-G_band) times fixed local log polynomials. For fixed maximum ordinary log M, all h/varying difference bins (both equatorial and radial cross comparisons) have logs at most H+M+O(1) by 1+|a-b|<=1+a+b. The number of possible choices of all the ordinary and difference logs below that maximum is at most a fixed polynomial of 1+H+M; the total number of such indices is finite and independent of J or the scale cutoff. Thus comparison bins do not contribute an extra exponential multiplicity to the spin count. They refine the shell partition; their true individual spin counts have already been included in the physical Schur ledger (section 1).

For (1), blend the first and last margins in (5) using a fixed sufficiently small positive theta. Since 7-80/23=81/23, theta<=23 epsilon/81 gives gain at least (7-epsilon)H+(3 theta/92)M. Summing M from zero to infinity with its fixed polynomial factor proves norm convergence and (1). The original full signed operator is the sum of these shell operators on the same Hilbert space, by finite-support coefficient equality and density exactly as in the earlier difference shell proof. There is no insertion of an external color/shape measurement at later layers.

For the exterior tail at cutoff L, at least one of S_m,S_n exceeds L. Write u=3L/32. The second and last bounds in (5) give a shell factor at most

    J^(-29/8) 2^(-max(u,(3/92)M- (29/8-80/23)H)).

The difference in the H coefficients is positive but fixed. Sum M up to the integer ceiling of (92/3)[u+(29/8-80/23)H], paying a fixed polynomial factor in 1+H+L and 2^-u. Beyond that threshold the remaining factor has genuine geometric decay 2^(-3(M-M_threshold)/92). Its polynomial is summable and gives the same order. This yields the exterior term of (2), uniformly if the longitudinal summation has ANY total-log cutoff refinement (restricting a shell or omitting radial bins can only reduce the absolute count). For radial terms omitted by S_r>R, use the third and last margins in (5), and note that 80/23>22/7. One can use gain at least (22/7)H+max(3R/14,3M/92), then the identical split and geometric sum gives the radial term of (2). The triangle inequality for the two omitted sectors remains valid. Because cutoff budgets depend only on the genuine ordinary dyadic logs determining each shell, the absolute shell estimates apply without cancellations or assumptions of operator commutation.

## 5. Improved actual singular spectrum and cyclic trace

The actual physical cap P_L retains at most C J^60 (1+H+L)^36 2^L orthonormal states including all their tag multiplicities. Each of 36 slice logs contributes dimension product bounded by J^36 2^L, and each of the 24 normalized four-leg invariant ranks is at most its true equator dimension C J. This is the existing exact cap total-log count; no new tag basis or geometry compression is used. By the min-max singular-value variational principle for P_L T_h P_L (finite rank), (2) with the radial cutoff removed gives

    s_(rank(P_L)+1)(T_h) <= C J^(-29/8) (1+H+L)^B 2^(-3L/32).

Choose L in terms of log2(n/(C J^60)) minus the fixed logarithmic allowance in the rank bound. Using 60*(3/32)-29/8=2 gives exactly (3), with a possible enlarged fixed log polynomial. For small n (where this choice of L is negative) use the actual whole norm bound (1), which is stronger than the desired RHS in that range after enlarging the uniform constant/polylog exponent. This is a high-spin tail on the ENTIRE physical singular spectrum. The proof is valid uniformly for arbitrary radial cutoff T_(h,R), since the exterior tail estimate was uniform and the whole shell estimate only becomes smaller under that restriction.

For every fixed h, even with small or zero punctures (absorb the fixed h logs into constants, or take J=1 and c,C bounding those finitely many h dimensions), (3) now gives compact T_h in S_p for EVERY real p>32/3. The same uniform singular tails hold for all physical radial and cap cutoff maps. Their norm convergence from (2) therefore implies convergence in S_p: for fixed finite leading singular values the difference converges to zero; the remainder is bounded by the two uniform singular tails at half-index via the standard singular-value sum inequality, summable to the p power. In particular for every INTEGER k>=11 (>32/3) their kth physical periodic powers converge in trace norm by the telescoping product and Schatten Holder with exponent k. At each finite cutoff this ordinary trace is precisely the true original cyclic band sewing including all its physical internal tags and radial labels in that cutoff. Therefore the regulated cyclic amplitudes have a regulator-independent physical trace limit Tr(T_h^k) for all k>=11 in this order. The original infinite-spin noncompact group integrations at each true vertex remained untouched. This does NOT assert absolute summability of a different expansion that takes entrywise absolute values of every side-tag term before the genuine finite contractions, or a trace at k<=10. Even k continue to give a nonnegative spectral moment sum for the actual self-adjoint T_h.

## 6. Joint normalized arbitrary-depth consequence at true matched h

At the actual reflected matched growing h the bivalent comparison gives rho_h>=c_gamma J^-48. It stays valid since our new upper bound controls but does not modify the original T_h or that positive history. With Ttilde=T_(h,L,R) and eta=||T_h-Ttilde||/rho_h, (2) gives

    eta <= C [J^(355/8) (1+H+L)^B 2^(-3L/32)
                + J^(314/7) (1+H+R)^B 2^(-3R/14)].

Choose for arbitrary positive integer depth k (possibly growing with J)

    U = 46H + 2 log2(k+1) + A0 log2(2+H+log2(k+1)),
    L = ceil(32 U/3),    R = ceil(14 U/3),

with the fixed A0 sufficiently larger than the fixed polynomial exponent B. The two exponent gaps are 46-355/8=13/8>1 and 46-314/7=8/7>1, so eta=O(J^-1(k+1)^-2). For eta<1 the true normalized S=T_h/rho_h and the finite regulator with its own full norm Stilde=Ttilde/||Ttilde|| satisfy ||S-Stilde||<=2eta. Their actual ordinary unmeasured powers hence obey

    ||S^k-Stilde^k|| <= 2 k eta = O(J^-1/(k+1)),

and the adjacent-depth mean obeys the corresponding (2k+1)eta upper. There is NO P_L inserted at intermediate slices of the true full S^k. This is an actual norm comparison between the complete unmeasured powers and the chosen finite regulator approximation, with significantly tighter sufficient total-spin budgets than the previous J^5/2^(-L/36) bounds. It is independent of any possible principal-space degeneracy. For a true spectral subspace |lambda(S)|>=q>0 its leakage outside P_L is at most 2eta/q; the min-max near-spectrum comparison at threshold q uses the same norm error and no assumption of a gap. Other h sectors may use these absolute estimates but their own normalized comparison needs a genuine separate rho lower (or the true shared norm with a known lower).

On the original regular fixed LS source, use the previous actual coherent-root bound ||R||op<=C J^-3/4. The physical source constraints m_i=H,g_mi=0 and that bound are added to the above true 51-coordinate ledger. The same actual comparison dichotomy for outgoing slice/equator pairs gives 12 more exact leaves across the three actual radial-order representatives, proving local G-C>=(10/9)H. Thus, by the source-column Schur and full shell summation (using the independent all-log coercive bound (4d), which still holds with reduced counts and added source root inequalities),

    ||T_h X_geo|| <= C_epsilon J^(-80/3+epsilon) polylog(J).

All actual outgoing colors and all their invariant shapes remain. This further sharpens the conditional true principal occupation/long-band criterion from difference-shell-pressure.md. For the original sharp curved cross amplitude Theta(J^-141), (1) also improves the guaranteed full-normalized direct floor to c J^-134-epsilon/polylog, still far below order-one. The known genuine radius lower remains J^-48; neither the sharper pressure upper nor coherent-source action bound equates this lower with the full spectral radius or claims a determined source-free principal overlap.

## 7. Verification and physical scope

radial-cross-shell-pressure-replay.py reconstructs the actual K5 root/side face rows, the additional true cross difference and symmetric radial-count inequalities, all targets and all 24 finite Farkas certificates with 51 coordinates, no optimizer. Twelve are direct whole/aggregate-tail witnesses; another twelve check the actual source-only outgoing comparison branch cover. It checks exact coefficient membership, the full 51-coordinate identity, positivity of every inequality multiplier and the no-carry budget. The companion JSON stores the exact trees and packed rows. RadialCrossShellPressureRows and RadialCrossShellPressureCertificate check the integer equality nuclei, incidence/exponent ledgers, actual Schatten threshold and normalized-regulator exponents. The entire noncompact Lorentzian integration, original all-tag DAG contraction, physical joint count and analytic spectral consequences are given as explicit mathematical deductions, not represented as a complete Lean proof of every Lorentzian integral. This is a source-free strict pressure and high-spin-controlled long-depth result for the original EPRL model, not a geometric code extension, a replacement dynamics or an externally imposed measurable transfer.
