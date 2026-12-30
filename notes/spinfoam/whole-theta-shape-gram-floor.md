[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Whole positive theta shape operator: a physical lower by the genuine minimal-K Gram squared

This is an independent fixed-real-gamma lower foundation for the true K5 theta operator with THREE length-two paths (some zero colors allowed) and a direct spin. It retains all vacuum factors and all Lorentz integrations. It proves a uniform Loewner inequality on the ENTIRE normalized physical invariant space, not only the expectation on one coherent tag. Applied to the actual separated-h complementary path cover it improves its positive spectral-end lower to J^-64 without changing any geometry or active face routing. Applied to nonresonant four nonzero high spins it provides a positive local polynomial weight on every shape direction, not yet a full global positivity or continuum propagation result.

## 1. A useful actual radial projector lower on the minimal K type

Use the genuine minimal principal-series carrier isometry E_y^a at y in H3, its projection P_y^a=E_y^a E_y^{a dagger}, and the physical spin dimension d_a=2a+1. Fix the ball B(o,2) in curvature−1 H3; let
    M_a = integral_B P_y^a dy .
It is positive and bounded, and commutes with the actual rotations at o by radial integration. In the unitary principal-series carrier each allowed compact K type has multiplicity ONE, particularly the actual lowest K type a. Thus the restriction of M_a to P_o^a is a scalar lambda_a I, and there are exactly zero cross blocks between that K type and its orthogonal complement. As M_a is positive, this implies the full carrier inequality M_a>=lambda_a P_o^a, even on vectors with arbitrary nonminimal-K components. This is not an assumed frame resolution on the full carrier.

The scalar is exactly
    lambda_a = (1/d_a) integral_B ||T_a(o,y)||HS^2 dy ,
where T_a=E_o dagger E_y. On the fixed shell 1<=d(o,y)<=2, the actual polar highest magnetic coefficient has the already verified large-spin magnitude limit |cosh r+i gamma sinh r|^-1, bounded away from zero for every fixed finite real gamma. This follows from the exact magnetic CP1 integral (or the genuine north-pole beta limit used in the earlier vacuum triangle coefficient). Thus the HS square is bounded below on this shell at all sufficiently large a. For the remaining finite set of smaller half-integer spins, continuity at T_a(o,o)=I gives a strictly positive integral for each. Consequently, uniformly over ALL a including zero,
    M_a >= (c_gamma/d_a) P_o^a .                                 (1)
The constant can depend on the fixed finite gamma. This lower also holds when tensoring with any other Hilbert factors. For a=0 it is simply the true spherical coefficient lower on its actual minimal type, not replacing its Lorentz representation by the trivial representation.

## 2. Extracting the full physical edge Gram from the positive theta

Let the three lateral path labels be a1,a2,a3>=0 and direct label s>=0, and I any unit invariant in their genuine four-leg compact tensor product. The two end tensors at the theta junctions are in the physical invariant pairing. As in the established two-four-wilson-transfer.md representation, fix the first middle site at o (y1=o). Write y2,y3 for the other two, and
    W_I(y2,y3) = integral_H3 dx
             [T_a1(o,x) tensor T_a2(y2,x)
                 tensor T_a3(y3,x) tensor E_x^s] I .
Each T_0 is the physical vacuum phi=d/sinh d. The normalized WHOLE theta operator is represented by its positive Gram
    <I,Q I> = (d_a1 d_a2 d_a3)^(-1/2)
       integral dy2 dy3 product_(i<j) phi(d(y_i,y_j)) ||W_I(y2,y3)||^2.
All actual vacuum links among middle sites are present. This is precisely one integrated K5 theta, not a product of arbitrary local edge matrices. Its positivity here is the established Gram identity; no general positivity of unselected spin-foam transitions is asserted.

For the mathematical lower test first truncate ONLY the x integral in W to a compact ball of radius R, obtaining W_R. At fixed y3 one can write
    W_R(y2,y3)=(I tensor E_y2^(a2 dagger) tensor I tensor I) Psi_R(y3)
with Psi_R a Bochner vector on the actual four carriers; no cutoff is imposed on y2 aside from the subsequent positive lower. Integrate y2 over B(o,2) and use (1):
    integral_B ||W_R(y2,y3)||^2 dy2 >=
                     (c_gamma/d_a2)||W_R(o,y3)||^2.
Now repeat with the other midpoint, giving
    integral_B^2 ||W_R(y2,y3)||^2 dy2dy3 >=
            (c_gamma^2/(d_a2 d_a3)) ||W_R(o,o)||^2 .
On this fixed product ball all three inter-midpoint true phi weights are bounded below by a positive universal geometric constant. The original W_R converges to W uniformly on compact midpoint sets in Hilbert norm: the product of the THREE minimum-K transfers, including any spin-zero factors, has an integrable far-x envelope C phi(d(o,x))^3 uniformly on such sets, while E_x^s is an isometry. This gives ordinary dominated convergence on B^2 and at o,o. Thus the preceding lower passes to the actual untruncated W. We took the positive norm-square test only AFTER the integral W was restored; this is not a lower on a selected signed Lorentzian chart, nor an invalid monotonicity claim for W_R itself.

At coincident midpoints, project the remaining direct carrier onto its true minimum K at o. The result is exactly the genuine physical four-leg boost Gram on the invariant space,
    (I tensor I tensor I tensor E_o^(s dagger)) W_I(o,o)
        = integral_H3 [T_a1(o,x) tensor T_a2(o,x)
                    tensor T_a3(o,x) tensor T_s(o,x)] I dx
        = G I .
The integral preserves the compact invariant subspace by rotational invariance. Therefore ||W_I(o,o)||>=||G I||. Restore the three normalized midpoint cups and choose as the anchored first midpoint the LARGEST of the three lateral dimensions; simultaneous Lorentz gauge invariance permits any of the three actual midpoint roots. This proves the new full invariant-space Loewner comparison
    Q >= c_gamma [max_i d_ai/(product_i d_ai)^(3/2)] G^dagger G .  (2)
No assumptions of comparable spins, absence of collinear configurations, or rank-one intertwiner spaces were needed FOR (2). Its conclusions in any sector depend on the actual G spectrum, not a postulated scalar G. This is substantially stronger than the earlier point-value plus connection-ball estimate at comparable spins, and applies directly to arbitrary tag superpositions, including full four-valent shape spaces.

## 3. Actual large-spin consequences at fixed ordinary gamma

* When only one lateral spin a is nonzero the direct s=a by Gauss. The actual two-high/two-vacuum edge booster has lower G>=c/d_a by the same polar highest-coefficient bound (its coefficient is the positive phi^2 weighted normalized trace of the squared transfer). Then (2) gives Q>=c d_a^-5/2, agreeing with the earlier sharp true triangle power. This is a consistency check with the full vacuum factors, not a replacement of their known asymptotic.

* For two high lateral spins and the third zero with direct s also high, all three nonzero spin ratios comparable and strict triangle gaps comparable to J, the actual scalar G is B4(a,b,s,0). The preceding separated-square analytic proof established uniformly G>=c_gamma J^-3/2 by the exact positive B3 formula and the O(J^-5/2) additional phi polar-tail error. In (2) the coefficient is of order J^-2, so
    Q(a,b,0;s) >= c_gamma J^-5 .
This improves the J^-11/2 conservative theta lower by half a power without any change to the physical normal or spin domain.

* For all FOUR labels comparable to J in a compact strictly polygonal ratio cone, assume additionally the genuine nonresonance margin
    min_(sigma_i=+/-1) |sum_i sigma_i j_i| >= delta J .
Then the actual physical edge Gram has the uniform two-sided bound c J^-3/2 I <= G <= C J^-3/2 I. For completeness the following direct fixed-gamma proof does not rely on pointwise shape convergence or an isotropic scalar ansatz. The Cartan magnetic form on any normalized I is a probability-weighted sum of products of its four diagonal t_{j,m}(r), supported on sum m_i=0. With the nonresonance margin, at least one actual deficit j_i-|m_i| >=delta J/4: replacing the m_i by their signed extremes would otherwise contradict the nonresonance. This gives the true polar bound C exp[-cJ min(r^2,1)] uniformly on every magnetic tuple and every I. At large r interpolate the suppressed coefficient with its spherical envelope, so phi^(7/2) times exp(-cJ/2) remains integrable with H3 radial volume. Thus all tails outside R/sqrt J have absolute integrated bound C J^-3/2 times a Gaussian tail tending to zero as R grows, plus exponentially small terms.

On compact scaled radii r=x/sqrt J, the exact magnetic beta formula of homogeneous-booster-operator-norm.md gives, uniformly for x in a fixed compact interval and all magnetic ratios m/j in [-1,1],
    exp(-i gamma m r) t_{j,m}(r)
       = exp[-(1+gamma^2)(j/J) x^2(1-(m/j)^2)/4] + o(1)
in the sign convention of that formula (the opposite phase convention gives its conjugate). To justify the uniformity without a high-spin angular ansatz, the beta variable S has mean m/(j+1), variance (1-(mean S)^2)/(2j+3). The modulus factor is [1+(1-S^2)sinh^2(r/2)]^(-j-1), and the exact phase is gamma j log[(cosh(r/2)+S sinh(r/2))/(cosh(r/2)-S sinh(r/2))]. Taylor has uniform remainder O(j r^3)=o(1). On any subsequence of magnetic ratios converging to an interior s, the normalized beta fluctuation sqrt(j)(S-E S) tends to the centered normal of variance (1-s^2)/2 by the usual beta CLT. When the ratio tends to either pole, that same fluctuation has variance tending to zero and hence tends to zero in probability. The mean phase differs from gamma m r by O(r). Bounded integrands and convergence in probability of S establish the stated limit also at the poles. Compactness of the scaled x and spin/magnetic ratio set promotes these subsequence limits to the asserted uniform statement.

The four magnetic phases CANCEL exactly on sum m_i=0. On every fixed compact x range the resulting real product is uniformly close to the displayed positive product, whose minimum over the compact ratios and x range is positive. In particular the integrated core 0<=x<=1 has a fixed positive lower, and 1<=x<=R becomes nonnegative for any fixed R at sufficiently large J. Choose R large enough to make the earlier absolute scaled tail smaller than half that core. Thus the full actual G quadratic form has the stated uniform lower for ALL normalized invariant vectors; the upper is the same polar-tail estimate. This derivation does not claim the eigenvalues equal one universal constant, and DOES NOT cover signed-resonance ratio walls (including four equal spins) using this argument.

In this nonresonant four-high regime (2) now gives the true whole theta lower
    Q >= c_gamma J^-13/2 I .
The genuine invariant dimension is the integer Clebsch interval intersection, of order J in a compact open strict quadrilateral cone: both pair intervals overlap at width comparable to J; admissible parities give the usual uniform unit spin increments. Hence all order-J independent genuine local tetrahedral shape directions carry a polynomial positive eigenvalue in this actual noncompact local graph. This is a uniform operator statement rather than counting merely the kinematic labels; it does not imply all those modes are near the top after arbitrary global band gluing.

## 4. Direct improvement on the genuine separated positive spectrum

Return to the already proved complement-paired eight physical 3-cell paths of separated-path-cover-positive-pressure.md. No path or exterior color is changed. Its j=0 term contains sixteen ordinary high triangles U>=c J^-5/2 and eight actual strict two-path theta factors, whose new lower from (2) is J^-5. The outer slice face product is J^16, the full longitudinal sum has the exact nonnegative complementary-square structure, and at the chosen j=0 all radial weights are one. Consequently the identical normalized cap vector now gives
    <m,T_h m> >= c J^(16-16*(5/2)-8*5) = c J^-64 .
It remains a lower on the actual positive spectral end of the true separated h full operator. It improves the previously rigorous conservative J^-68 and hence the relative total-log cutoff factor in full-spin-hyperbolic-budget-spectral-cutoff.md from J^73 to J^69 on this family. The already stated joint normalized cutoff schedules remain sufficient, or their leading coefficient 74 may be replaced by 70. The actual global upper J^-1/288 polylog and coherent window J^-13 remain far apart from this lower. The local shape-spectrum result above concerns the particular true theta Gram Q; it is not positivity of all signed EPRL bands, a global rank statement, or a continuum refutation/chosen phase.

Verification: WholeThetaGramFloor.lean verifies the finite signed-closure/deficit implication and the cleared physical exponents. The actual radial-projector and complete Gram comparison, magnetic beta asymptotic and nonresonant four-leg operator proof are analytic with the stated precise domains, not a claim of an end-to-end kernel evaluation of the noncompact Lorentz theory.
