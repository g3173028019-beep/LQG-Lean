[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Hyperbolic-cross full-spin regulator: uniform joint growing-h and arbitrary-depth normalized convergence

This develops a genuine quantitative approximation and positive near-spectrum control from the actual CP12 all-scale power bounds; it is NOT another finite-dimensional toy transfer. Work with the real full 24-cell Lorentzian EPRL band, ordinary weights and genuine finite side identities. Equatorial puncture dimensions are comparable to J. Fix the usual finite real Immirzi parameter (the uniform absolute kernel estimates themselves hold for real gamma). The prior true separated-h spectral pressure upper and positive-path lower are preserved. The new point is a regulator by TOTAL logarithmic budget, not a box forcing every individual spin below the same enormous maximum, and explicit joint normalized powers and near-spectrum comparison.

In particular the genuine fixed-h transfer is in Schatten class p>36 (previous simple box argument only gave p>14400); the actual periodic band trace is well-defined as the full physical radial/slice cutoff limit for integer depth k>36. For generic reflected separated growing-h sectors, or the actual common-normalized area-coordinate family containing them, the normalized long-strip operator can now be approximated at an explicitly controlled finite total spin budget uniformly for arbitrary k=k(J). Near-peripheral counting ranks and spectral-subspace leakage can be controlled even without a gap at the comparison threshold. This does not assert that the normalized coherent geometry propagates, nor refute it.

## 1. A stronger use of the existing EXACT all-scale certificate

Let H=floor(log_2 J), and let m_e,n_e,r_x be dyadic logs (nonnegative integers) of the actual 36 left/right slice dimensions and 14 longitudinal dimensions. H differs from every fixed macro h log by O(1). At a link triangle t label its three r_i and opposite m_i,n_i by rank as previously. Write the true exponent G_t and symmetric shell cost C_t of the integrated all-tag operator bound exactly as in full-separated-equator-spectral-pressure.md. In particular C includes true half-face normalization, both spin weight and count for r, and symmetric left/right spin counts compatible with side Gauss. We use ONLY the unflagged (B) part of that certificate, not a new LP or a guessed spin hierarchy:
    G_t-C_t + 5H/24 >= +/-(x-H)/24
for EVERY local x among the nine real logs. The 36 exact tail Farkas witnesses were already independently replayed on the original physical inequality rows; dropping flags and dropping zero-flag near-equalities is part of their definition. Thus the local margin dominates the maximum absolute deviation divided by 24. It also dominates the sum of the three positive deviations on any one chosen type (m, n or r) divided by 72, simply because max of three nonnegative numbers is at least their average.

Define the full positive total log budgets
    S_m = sum_(36 edges e) (m_e-H)_+ ,
    S_n = sum_(36 edges e) (n_e-H)_+ ,
    S_r = sum_(14 vertices x) (r_x-H)_+ ,
and D = max of ALL absolute deviations |m_e-H|, |n_e-H|, |r_x-H|. Every physical slice edge occurs at exactly two triangles; every physical longitudinal vertex occurs at four or six triangles. Hence the genuine complete band negative gain after its symmetric cost obeys the stronger useful form
    G_band-C_band >= -5H +
       max( S_m/36, S_n/36, S_r/18, D/12 ).                      (1)
For the D bound choose ONE real variable attaining D; it occurs at least twice, regardless of how other labels fluctuate. This uses upper bounds on the actual all-tag block norms, including the signed finite side contractions. It does not use a restriction to macro slice colors, trivalent cap tags, roots at fixed label sizes, or an absolute elementwise replacement of entangled cap tensors.

This aggregate bound is especially useful for highly unbalanced configurations. It captures a total-log budget in one cap with only denominator 36 instead of a 36th power of a single worst-spin box, and an independent stronger longitudinal budget. No small-spin case or arbitrarily large high-spin cluster is omitted.

## 2. Norm tails with full radial/slice regulators

Write P_L for the orthogonal physical cap projection onto all spin configurations with S_m<=L (and ALL their physical tags). Write T_(h,R) for the ordinary transfer with S_r<=R in its longitudinal sum, leaving all original noncompact group integrations, every actual compatible finite side tag and unrestricted cap labels unchanged. Let
    T_(h,L,R) = P_L T_(h,R) P_L .
Both S budgets use integer dyadic logs; the resulting spin supports really are finite, although no fixed upper bound on an individual physical spin relative to J was assumed in deriving the estimates. All cutoff tests are invariant under cap reflection, so the truncated operator is still self-adjoint in the same physical Hilbert space. It need not be positive. No division by a cutoff-dependent spin face weight was introduced.

At fixed input m, use the same weighted block Schur test as in the established compact transfer. The genuine side polygon inequality gives the count of n_e labels in a dyadic range at most const exp2[min(n_e,max(r_x,r_y))]. Also
    min(n_e,max r)-min(m_e,max r)=n_e-m_e+O(1)
on every allowed label hierarchy. Thus the difference between symmetric and one-way color counts cancels exactly (up to bounded factors) against the Schur test weight w(n)^(-1/2)/w(m)^(-1/2), w=product of physical slice dimensions. There is no cap-tag multiplicity factor in the block Schur norm. Both radial face dimensions and radial dyadic counts are already included in C. The column argument is identical.

For omitted spin terms of T_h-P_L T_h P_L at least one of S_m,S_n exceeds L, and for omitted radial terms of T_h-T_(h,R), S_r>R. In the first case put u=L/36, in the second u=R/18. Bound (1) leaves shell factor at most
    C J^5 (1+H+D)^A 2^(-max(u,D/12))
for their appropriate one-way weighted block-majorant contribution, after summing the actual label counts in that shell. The fixed power A absorbs all prior integrated Lorentz log factors, and bounded dyadic/rounded h errors only change C.

The number of POSSIBLE remaining dyadic tuples (36 output and 14 longitudinal logs) with maximal deviation in [D,D+1) is at most C(1+D)^50, uniformly in the fixed input m and in H: each log is in [max(0,H-D-1),H+D+1]. This observation avoids paying an additional exponential cost to keep the other labels summable. Split the D sum at 12u. Below it there are polynomially many bins; above it put D=floor(12u)+s, leaving a geometric 2^(-s/12) factor times fixed log polynomials. Consequently
    sum_(D>=0) (1+D)^50 (1+H+D)^A 2^(-max(u,D/12))
       <= C(1+H+u)^(A+51) 2^(-u).
All variables, including very low relative scales and arbitrarily large simultaneous scales, were included. This proves the absolute regulator error
    ||T_h - T_(h,L,R)|| <=
      C J^5 [(1+H+L)^B 2^(-L/36) + (1+H+R)^B 2^(-R/18)] .     (2)
The triangle inequality for the two omitted sectors follows from the same positive block majorant; it does not assume commuting cutoffs or cancellation of the omitted spin terms. B is a fixed exponent. In particular the same exterior tail bound holds uniformly if the longitudinal sum already has ANY aggregate R cutoff. This is a true operator-norm bound, not a bound on individual diagrams, a large-boost selected chart, or a guessed relative amplitude.

## 3. Rank and Schatten improvement: a total-budget cap rather than a 36-spin box

For a cap configuration under P_L all 36 dyadic logs lie in [0,H+L], and the sum of their positive excursions from H is <=L. The number of spin labels in a fixed such log tuple is <=C product_e 2^(m_e) <=C J^36 2^L. There are at most (1+H+L)^36 possible log tuples. The rank of each genuine four-leg cap invariant is at most the smallest incident dimension, in particular <=d_h<=CJ. Thus the ENTIRE cap tag tensor rank costs at most C J^24 for these 24 tetrahedra. Altogether
    rank(P_L) <= C J^60 (1+H+L)^36 2^L .                         (3)
This is a direct count of actual physical orthonormal cap labels (an upper; their fusion admissibility can only lower it). A single maximum-spin cutoff at J 2^L would instead pay 2^(36L); that is precisely what the total budget avoids.

Using P_L T_h P_L as the finite-rank approximant in the singular-value min-max theorem and the exterior part of (2), one gets
    s_(rank(P_L)+1)(T_h) <= C J^5(1+H+L)^B 2^(-L/36).
The same estimate is uniform for all radially cut T_(h,R). Removing the cap cutoff by monotone increase means a compact map on the full ordinary slice Hilbert space, not just pointwise convergent matrix elements. Equivalently for all n>=1 after enlarging constants,
    s_n(T_h) <= C J^(20/3) n^(-1/36)
                             (1+log(2+J+n))^B1 .
Indeed choose L at least the integer part of log2[n/(C J^60)] minus 36 log2(1+H+log2 n), minus a fixed safety constant, so (3) is below n. The factor 2^(-L/36) costs J^(60/36) and a fixed logarithm. For small n the positive unflagged bound with u=0 dominates this statement. The earlier strict separated full norm upper still applies as an independent, much better bound on s_1 there.

In particular for EACH fixed finite h, T_h belongs to Schatten class p>36; all radial truncations have uniform such tails. The statements for h outside the comparable family also hold with constants depending on that finite h, by treating its h logs as bounded additive errors (H fixed) in the unflagged hierarchy; the uniform growing-h formulas are asserted on the comparable family. No h-independent fixed bound for all externally summed h is inferred.

The actual full radial/slice cutoff maps converge to T_h in S_p for p>36, not just in norm. For example the singular-value inequality for a difference bounds its tail by the two uniform tails at half indices; any fixed finite leading part goes to zero by (2). Thus for every integer k>36 the finite regulated cyclic band traces converge to Tr(T_h^k), by telescoping and Schatten Holder using S_k. For finite cutoffs these traces are EXACTLY the physical periodic repeated-band sewing with its radial and common slice cutoffs and original side identities. This proves a cutoff-independent physical cyclic trace in the indicated order for integer depth at least 37, and for even depths a nonnegative sum of spectral powers. It DOES NOT assert absolute convergence if all individual side-tag terms are expanded before their genuine finite contractions, nor a closed amplitude after summing external h. It significantly improves the earlier intentionally weak Schatten p>14400 consequence of a maximum-spin box.

## 4. True joint normalized refinement, not only fixed exterior data

Let rho_h=||T_h|| in one of the actual reflected separated growing-h sectors for which the recently constructed complementary path positive lower applies. Or let T_J be the direct sum over the actual finite exterior h support of the curved equator packet family and rho_J its COMMON norm. This family contains exact complement-reflected integer h of the above geometry, so the genuine J^-68 positive lower also applies to its common norm. Constants are uniform in a compact smaller separated area box; the direct sum upper/tail bound needs only comparable h and is uniform even at its other allowed h. A conditioned sector with no proved lower of its own is not covered by the individual normalization step.

Apply the direct sum of the same aggregate regulator at each h with the SAME J,L,R. The full and truncated symbols are T and Ttilde; the latter has natural reflection symmetry and finite rank at each h. Write rho=||T|| and rhotilde=||Ttilde||. For
    eta = ||T-Ttilde||/rho,
the preceding physical lower gives
    eta <= C J^73 [(1+H+L)^B 2^(-L/36)
                         +(1+H+R)^B 2^(-R/18)] .              (4)
If eta<1, the finite regulator is nonzero. Its OWN common norm obeys |rhotilde-rho|<=eta rho. Consequently for the actual common-normalized contractions S=T/rho and Stilde=Ttilde/rhotilde,
    ||S-Stilde|| <= 2 eta .
This uses a common calibration in each model, never a hidden per-h scalar.

For any integer interior depth k>=1, the REAL unmarked successive band multiplications therefore satisfy
    ||S^k-Stilde^k|| <=2k eta,
by the elementary telescoping identity and both full operator norms one. The corresponding adjacent-depth averaged response (S^k+S^(k+1))/2 differs by at most (2k+1)eta. These norm controls hold on arbitrary cap superpositions and their entanglement, not just products of locally coherent tags or a measured-window power.

For example put
    U=74H + 2 log2(k+1) + A0 log2(2+H+log2(k+1)),
    L=ceil(36 U),     R=ceil(18 U),
with the fixed A0 larger than the log exponent in (4) by two. Then eta=O(J^-1 (k+1)^-2) and the normalized unmarked depth-k discrepancy is O(J^-1/(k+1)), uniformly for ANY integer k=k(J)>=1. This is a genuine simultaneous growing-puncture AND arbitrary-depth spin-regulator convergence. Unlike the earlier fixed-h statement, the positive full norm lower makes the relative error controlled as exterior spin and depth both vary. The sufficient regulator budgets are very conservative and grow with log J and log k; via (3) the finite-cutoff rank is at most polynomial in J,k with large exponents. We have not claimed that a physically preferred much smaller cost cutoff suffices.

## 5. Near-peripheral spectral projection and bandwidth consequences

For q>0 arbitrary, let E_q be the full spectral projection of S onto |lambda|>=q. This includes positive/negative peripheral branches, so no hidden general positivity is assumed. Every vector in E_q is in the range of S on that subspace, whose inverse has norm <=1/q. Since Stilde has its range in P_L,
    ||(1-P_L) E_q|| <= ||(1-P_L) S||/q <=2 eta/q .
Thus the complete near-spectrum subspace is quantitatively retained by the ACTUAL total-log cap bandwidth. No gap or simplicity assumption was needed. For positive spectral ranks N_S(q)=rank(1_(S>=q)) at q>2eta, the compact self-adjoint min-max theorem yields
    N_Stilde(q+2eta) <= N_S(q) <= N_Stilde(q-2eta) .
This also holds on each physical equator window independently, with each operator using its full common normalization. For q=exp(-c/k), the preceding budgets make the allowed threshold displacement o(1/k); hence the real near-top rank necessities of full-curved-equator-spectral-pressure.md can be compared against a finite spin matrix without an uncontrolled exterior/growing-depth truncation. We are NOT claiming equality of projectors without a gap, only quantitative leakage and rank bracketing.

These statements provide a stronger independent foundation under the positive and negative spectrum, with physical total spin bandwidth rather than a toy sequentially measured strip. They are not a proof that the required J^13 near-peripheral cluster occurs, nor a proof that it does not. The extensive gap between available absolute lower and upper pressures remains the bottleneck for a sharp relative semiclassical comparison.

Verification: FullSpinHyperbolicCutoff.lean checks the actual shared-edge and vertex incidence counts, cleared aggregate-tail constants, rank and relative exponent arithmetic. The underlying 36 all-scale tail certificates are the previously exact Farkas identities, not duplicated here. The Lorentzian all-tag operator estimates, weighted Schur tail, Schatten approximation, and spectral perturbation statements are analytical with their explicit domains; no kernel verification of the full integrals is claimed.
