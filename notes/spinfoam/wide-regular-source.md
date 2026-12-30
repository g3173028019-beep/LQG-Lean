[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine wide-color regular macro packets, with a sharp dyadic root-site operator improvement

The previous angular-spoke-pressure.md result proved for the complete original Lorentzian EPRL band the single regular LS color/tag cap estimate ||T_h X||<=C_epsilon J^-55+epsilon polylog, beating its established genuine matched pressure lower J^-48. That was not sufficient to control a conventional square-root-width packet with 36 independent color coordinates, since the number of physically possible color lists in such a box can be J^18 up to logarithms. We now prove a sharper source **operator** estimate, complementing its earlier Hilbert-Schmidt estimate, and use the genuine side compact polygon count to obtain

    ||T_h X|| <= C_epsilon J^(-58+epsilon) polylog J           (1)

for every such one-color regular cap source, with all constants uniform on the fixed compact strictly nondegenerate LS source patch. It includes the complete output, all shapes, ordinary spins, side histories and noncompact integrations.

Consequently, on the established true comparable matched growing h family with its original pressure lower rho_h>=c J^-48, an arbitrary normalized coherent superposition of one such regular product tag ray at each allowed color list in a 36-color box of width O(sqrt(J log J)) satisfies

    ||(T_h/rho_h)^k X_packet|| <= C_epsilon J^(-1+epsilon) polylog J,
                                               every k>=1. (2)

All phases are arbitrary, and the output and all intermediate paths are wholly unrestricted. No new physical normalization or effect between bands occurs. This is a genuine wider class than the previous single color result; exactly how more general noncoherent tag superpositions, larger color widths or different normalization scales behave remains open.

## 1. Conditional root-spoke bound for the actual regular source isometry

Use the genuine normalized source invariant I of the previously fixed uniformly regular compact LS patch, all its four dimensions comparable to J. The actual matching-leg compact isometry C_u: V_u -> V_a tensor V_c tensor V_b is obtained from I by the unitary invariant dual on u and the factor sqrt(d_u). Its source site is

    B=∫ f(x) K_x E_x^(u dagger) dx,
    K_x=(E_x^a tensor E_x^c tensor W_b(x)) C_u,

with the actual two rim carrier isometries, normalized root spoke, and f=phi(d(o,x)) on the logarithmic proof ball, zero outside. All genuine orientations can be read in the corresponding contragredient factors. The ordinary original all-tag site operator bound is C/sqrt(d_u A), which for this regular source is O(J^-1). We shall improve its OPERATOR norm, not change the physical source invariant normalization.

The prior true coherent density result holds uniformly for ANY pair of its compact legs, in particular the pair (u,b):

    ||rho_ub||op <= C J^-3/2.

This follows from the exact compact pair-spin Schmidt probabilities O(J^-1/2) in irreps of dimension comparable to J, with exponentially small lower-spin probability, as in coherent-site-pressure.md. For any unit vector v on the matching carrier V_u, the corresponding conditional compact normalized vector C_u v has the exact density relationship to the source I. In particular

    ||(Id_(a,c) tensor W_b(x)) C_u v||²
      = d_u Tr[(|v^dual><v^dual| tensor W_b(x)^dagger W_b(x)) rho_ub]
      <= C J^-1/2 (1+1_(R<1)R^-2),   R=d(o,x).

The equality is the actual Schmidt/isometry relation (v^dual denotes the genuine unitary-dual/conjugate identification); the inequality uses d_u~J, the regular pair density and the true normalized root transfer HS envelope. The uniform op norm of W_b supplies the other bound by a constant. Thus conditional amplitude obeys

    a(R) <= C min(1,J^-1/4 sqrt(1+1_(R<1)R^-2))
          <= C min(1,J^-1/4/R) for 0<R<=1,
    a(R) <= C J^-1/4 for R>=1.                              (3)

This is a uniform bound over arbitrary matching input v, not merely a fixed pure site HS pairing.

The genuine double-polar exclusion for the rim pair (a,c) of I also extends uniformly to these conditional vectors. For any common-axis double-polar projection P_pol on the two compact rim legs,

    ||(P_pol tensor Id_b) C_u||op²
      <= Tr(C_u^dagger (P_pol tensor Id_b) C_u)
      = d_u Tr(P_pol rho_ac)
      <= C exp(-c J).

The last step is the established true regular LS double-polar exclusion (absorbing a polynomial J factor). Applying W_b(x) on the third compact factor commutes with this polar test and has uniformly bounded operator norm. The small polar mass therefore remains uniform for conditional vectors and arbitrary root x, simultaneously with the sharper conditional norm (3).

## 2. A true dyadic rooted factorization and relative Gaussian operator kernel

For a chosen region E of the integration in H³ let f_E=f 1_E. Factor its genuine site map B_E=L_E R_E on the actual L² of normal variables with compact V_u multiplicity, where

    (R_E v)(x)=sqrt(f_E(x)) E_x^(u dagger) v,
    L_E g=∫ sqrt(f_E(x)) K_x g(x) dx.

Then ||R_E||²=||∫ f_E(x) P_x^u dx||. The L_E^dagger L_E kernel is exactly sqrt(f_E(x)f_E(y)) K_x^dagger K_y. On a rooted dyadic shell E of radius scale R<=1, let a_R be the uniform upper from (3) on that shell. Test K_x^dagger K_y against any two unit V_u vectors. It is the actual pairing of their conditional compact tensors after W_b with the two real compressed rim matrices at x,y. Apply their joint polar decomposition, as in the previous actual regular-source site analysis. The genuine single-wedge pole estimate

    |t_m(r)|<=q(r)^(j-m+1)+q(r)^(j+m+1),
    q(r)=(2 cosh(r/2)-1)^-1,

and uniform op bound C phi(r) imply for the non-double-polar rim pair the bound C phi(r)^(3/2) exp(-cJ tau(r)), with tau(r)=r² for r<=1 and tau(r)=r for r>=1 (up to a fixed positive constant). Indeed -log q(r)>=c r² near zero and grows at least c r for r>=1, by the explicit formula. The true polar pair has the uniform exponentially small conditional mass just proved. Polar Cauchy on conditional vectors then gives, for both x,y in this same region,

    ||K_x^dagger K_y||op <= C [
       a_R² phi(r)^(3/2) exp(-cJ tau(r)) + phi(r)^2 exp(-c'J)
    ].

Here their two positive absolute expectations are each at most the displayed common envelope, so bounding their square-root product by that same envelope is valid; no mixed-root conditional mass is discarded. The polar set uses the genuine total polar projector in the same actual Cartan compact frame, and its uniformity over common axis was established in the coherent source density result.

Since sqrt(f(x)f(y))<=C exp(-r/4) by phi comparability and the triangle inequality R_x+R_y>=r, the radial L1 Schur kernel bound on real H³ is

    ||L_E^dagger L_E|| <=
         C a_R² J^-3/2 + C exp(-c''J).

The nonpolar term has the 3-real-dimensional Gaussian integral at r<=1 and a genuine J-linear exponential beyond 1; the polar remainder has phi(r)^2 exp(-r/4), strictly integrable against the H³ volume. This yields uniformly

    ||L_E|| <= C J^-3/4 a_R + C exp(-c'''J).

On the entire region R>=1 the same proof holds with a_R=C J^-1/4, including arbitrarily large actual normals in the logarithmic proof ball.

## 3. Genuine small-ball projector op bound with the real CP¹ kernel

We need the small radius improvement for the matching-leg factor, rather than applying the ordinary fixed-radius projector bound with no radius dependence. Let 0<R<=1 and use a smooth positive cutoff chi_R>=1 on B(o,R), supported in B(o,2R), whose centered local derivatives of order l are O_l(R^-l). Let d=2j+1 be the actual matching dimension, n=d-1. The earlier true CP¹ stabilizer-rotation IBP of vacuum-triangle-tail.md applies to M_R=∫ chi_R(x) P_x^j dx. At fixed two unit spinor rays z,w let s=|det(z,w)|. Its genuine kernel is d times the integral of chi_R times the normalized mixed Gram entry to its actual power n, the CP¹ normalizing a_z^-1 a_w^-1 and the phase. The support is within a fixed bounded ball, the true Gram modulus is <=1, and the two norm denominators are bounded below there. The raw kernel bound is C d R³ because the actual H³ small ball volume is O(R³).

For s>0 use the same actual one-parameter SL2 stabilizer subgroup from the original argument: it keeps both norms and their phase ratio unchanged and rotates the mixed Gram entry by a phase with exponent n. The divergence-free Haar vector field has coefficients and every fixed centered derivative O_k(1/s) on the fixed enclosing ball, by the explicit 2x2 inverse; its k iterates on chi_R are O_k((s R)^-k), supported in the shrinking ball. Integration by parts k times BEFORE taking absolute values therefore gives C_k d R³ (n R s)^-k. Combining with the raw bound yields the exact-scale uniform kernel majorant

    |M_R(z,w)| <= C_k d R³ (1+n R s)^-k.

The genuine probability sphere measure at fixed ray is 2s ds. With any fixed k>2 Schur gives ||M_R||op<=C d R³/(1+nR)². In particular for R>=1/d, where d>=2 and n is comparable to d,

    ||∫_(B(o,R)) P_x^j dx||op <= ||M_R||op <= C R/d.         (4)

We used the positive smooth majorant in operator order. For R<1/d the trivial genuine volume bound C R³ is also available. The proof constants are uniform at the shrinking radius; differentiating a fixed-radius estimate without tracking support volume would NOT have implied (4). Taking a positive f<=1 and any dyadic shell inside B(o,R) can only reduce the actual projector integral in order.

## 4. Dyadic sum resolves the root conditioning loss without a fake boost cutoff

Partition R<=1 into genuine disjoint dyadic shells [R/2,R] with R=2^-s. For R>=1/d_u use (4), and the preceding relative Schur bound on each actual shell; then

    ||B_E||op <= C J^-5/4 sqrt(R) min(1,J^-1/4/R)
                  + exponentially small terms.

The first factor J^-5/4 comes from J^-3/4 in L_E and d_u^-1/2 in R_E. The dyadic maximum of sqrt(R) min(1,J^-1/4/R) is attained at scale R~J^-1/4, with magnitude J^-1/8; each side of that scale is a summable geometric progression. For shells below 1/d_u use volume to bound R_E by C R^(3/2), and L_E by C J^-3/4; their sum is O(J^-9/4). The number of other shells is O(log J); the small exponential remainders are harmless, and the infinitely many extremely small shells are summable after the volume factor. On the outer region d(o,x)>=1 we have ||L_E||<=C J^-1 and the original full f-weighted projector op bound ||R_E||<=C J^-1/2. Combining these actual pieces of the original integral by the norm triangle inequality gives the genuine regular source improvement

    ||B_source||op <= C J^-11/8 polylog J.                  (5)

The half-power J^-11/8 is the actual site operator power for the prepared normalized source, compared to its prior J^-1. No regularity is assumed for any other site and the unrestricted normal-tail restoration of the full vertex works as before: the fixed increase in dimension power can be absorbed by choosing sufficient logarithmic proof-ball radius, not inserting any cutoff in the final EPRL amplitude.

## 5. Source-as-operator in the real matching pairs and actual side Gauss alternatives

In the existing 59-variable angular-spoke-pressure local rows retain every old root and count inequality. When the fixed regular source is nonroot, there are now two physically valid ways to synthesize its actual matched pair:

* Use it as the HS site with the previous additional 3H/4 gain, and the partner's ordinary direct-sum operator bound.
* Use it as the OP site with additional 3H/8 by (5), and the partner as the HS site with the universal additional root-spoke log/2 by the already proven angular-spoke HS result.

The other pair uses that same universal HS gain of either selected member. If the source is root, keep both universal HS partner-pair choices and its regular 3H/4 root comparison. All arbitrary tag superpositions and correlations on the other sites are controlled by the prior exact orthogonal direct-sum row argument, since ONLY the source OP role uses a fixed prepared state.

There is a further physical source-side compact polygon necessity. At every actual side tetra opposite rank i, its four incident spins carry the fixed macro input m_i, variable outgoing n_i, and two actual radial vertices r_j,r_k. Thus at least one of n_i,r_j,r_k must have macro dimension >=c_0 J for a fixed c_0>0 coming from the minimum source spin ratio and the polygon inequality. Split the true radial variables into low (<a J) and high (>=a J) with fixed a sufficiently smaller than that source ratio. In each real radial ordering, the high variables are exactly the upper 0,1,2 or 3 ranks. Their logs obey the corresponding inequalities r_i<=H+O(1), or r_i>=H-O(1). If both radials on a true side are low, the same polygon condition forces its outgoing n_i>=H-O(1). This is not an assumption of common or bounded radial dimensions; the high regime extends without upper cutoff. The actual outgoing cap polygon also forces at least one of its three n_i comparable to or greater than J.

The finite cover is explicit. In each of the three radial-order representatives up to outer-rank reversal:
* zero high radials forces all three n_i macro (one outgoing cap alternative suffices);
* exactly one high radial forces n_i macro on the side opposite that unique high vertex (one outgoing cap alternative suffices);
* two or three high radials permit all three outgoing cap polygon alternatives, which are kept separately.

There are therefore eight physical cases per radial-order representative, 24 overall. Within each, impose the same true fixed source color equality m_i=H+O(1), g_m=0 and all original 59-coordinate shell rows with the two new pairing-role choices. The exact rational witnesses give

    G-C >= (29/12) H

in EVERY leaf, including the arbitrary unbounded high-spin regimes. The new actual OP rows and side polygon comparisons are not numerical spin samples. Their signed coefficient equalities, positivity of multipliers and exact finite branch cover are independently checked. Summing over 24 physical cells gives 58H. Blend with the same already established independent all-log coercivity to restore the full infinite dyadic shell sum with arbitrary epsilon loss. This proves (1) with the complete genuine ordinary radial/tag/noncompact transfer, not merely a selected output.

## 6. The actual broad incoming color packet and full unmeasured depths

For each true admissible color list m in one fixed 36-coordinate macro box with at most Delta=O(sqrt(J log J)) possible labels per actual physical slice face, take ONE normalized true regular product LS cap X_m from the same uniform patch (do not assume any particular shape relation across the lists). Different actual color lists label mutually orthogonal physical tag spaces. Therefore for arbitrary complex coefficients a_m with sum |a_m|²=1, the physical coherent superposition

    X_packet=sum_m a_m X_m

is a genuine unit vector, and its entire exact unmeasured output obeys by the triangle inequality and actual color count

    ||T_h X_packet|| <= C_epsilon J^-58+epsilon polylog sqrt(#lists)
                     <= C_epsilon J^-49+epsilon polylog.

Indeed #lists<=Delta^36=O(J^18 polylog J). This includes arbitrary phase structure across the color amplitudes, without assuming it enhances or cancels the unrestricted output. The actual comparable matched pressure lower rho_h>=c J^-48 yields (2); its actual full near-principal spectral mass for |lambda(S)|>=q is at most C q^-2 J^-2+2epsilon polylog, and ALL actual long-band cross amplitudes from this specific packet are bounded by its whole first-output norm, even with arbitrary nonregular intermediate paths.

This proves suppression for the usual square-root-width product color windows of these **one regular product LS tag per color** coherent packets (and arbitrary smaller color supports). It does not claim a bound on arbitrary superpositions of independent shape tags within each color, a wider color annulus of all 36 macro dimensions, different physical scalar normalization, or every semiclassical state of LQG. The numerical exponent of rho_h itself is not fixed beyond the known true bounds; genuinely positive principal-state physical geometry and alternative actual geometric preparations remain to be constructed separately.

## Verification

wide-regular-source-replay.py reconstructs the 59 true rows, the source OP and opposite HS choices, the real side polygon inequalities and all 24 radial/side/cap leaves, checks all nonnegative rational Farkas weights and exact integer coefficient identities with no optimizer, and regenerates WideRegularSourceRows and the three native certificate leaves. The actual positive conditional density, small-ball CP¹ stabilizer derivative scaling, dyadic normal-operator estimate and ordinary full unmeasured color sum are analytic proofs in sections 1-6. These are not asserted kernel-formalized in their entirety from the integer nuclei.
