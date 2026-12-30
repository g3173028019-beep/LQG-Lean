[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete original EPRL pressure J^-30 and genuine all-depth suppression of a fixed regular macroscopic incident cap

This establishes a materially new bound for the actual unrestricted Lorentzian EPRL band, not an isolated geometric matrix coefficient. The central analytical improvement is a universal integrated nonroot site bound for ANY normalized compact invariant tag, which also works inside the ordinary all-tag 2|3 flattening. It retains a root-spoke dimension factor AND a rim dimension factor simultaneously, by angular averaging of the true positive compressed relative matrix AFTER polar decomposition and symmetric Cauchy. No assumption of independent magnetic legs is made.

For the same original 24-cell link and any genuine comparable conserved exterior h with all 24 dimensions between fixed positive multiples of J, at fixed finite real gamma, we obtain

    rho_h=||T_h|| <= C_epsilon J^(-30+epsilon) polylog J.     (1)

For an actual normalized fixed single-color regular LS product cap X with its incident colors all comparable to J and the same strictly nondegenerate compact shape patch as spoke-coherent-cap-pressure.md, the stronger genuine ordinary output bound is

    ||T_h X|| <= C_epsilon J^(-55+epsilon) polylog J.          (2)

This includes ALL outgoing color/tag states and all ordinary radial histories, side identities and noncompact integrals. For the previously constructed genuine matched growing h family, the true unrestricted positive pressure lower rho_h>=c J^-48 then implies

    ||(T_h/rho_h)^k X|| <= C_epsilon J^(-7+epsilon) polylog J
                                    for EVERY integer k>=1. (3)

Thus the entire normalized unmeasured response of this particular regular incident preparation tends to zero, independent of depth, even if depth grows arbitrarily with J. In particular, later returns through nonregular or nonmacro intermediate sectors cannot yield an order-one amplitude from this fixed source under the genuine relative full-pressure calibration. This is stronger than the previous regular-output and macro area-window suppression: no target regularity or output projection is needed. It uses only the real known pressure lower, not an assumed sharp pressure exponent. We do NOT infer failure of the entire theory, or the same result for every broad incoming color/shape superposition or different normalization.

## 1. Genuine nonroot integrated site and its previous bottleneck

In the original all-tag integrated K5 vertex proof, choose root o and an opposite matching of the other four sites. At a nonroot site let u denote the matching leg, a,c the two rim legs and b the root spoke. As in one-fixed-face-root-flattening.md and full-macro-area-window-operator-bound.md, on a logarithmic proof ball of radius R0=C log(2+D), D the largest of the ten true spin dimensions, the normalized site map B/sqrt(d_u) is the integral of the true invariant I with the actual minimal-K carrier isometries and the uncontracted root-spoke normalized transfer

    f(x)=phi(d(o,x)) 1_(B(o,R0))(x),   phi(R)=R/sinh R,
    W_b(x)=T_b(o,x)/phi(d(o,x)).

All four actual components of the normalized SU2 invariant I are retained in the squared HS overlap at normals x,y. Put

    I_x = (Id_(a,c,u) tensor W_b(x)) I.

With the genuine unitary magnetic duals this formula is interpreted in the corresponding conjugate factor if necessary; the ordinary conjugation/epsilon maps do not change compact irreducibility or the following norm bounds. The matched leg is moved by the same isometry as in the original site proof, so its actual contribution in the squared HS pairing is the minimal-K compression (or its adjoint in the relevant oriented slot), not a new independent sum. Thus the overlap for the squared norm of B/sqrt(d_u) has the exact physical form of a pairing of I_x,I_y against three true relative compressed transfers on a,c,u. We use their established norms

    ||T_j(x,y)||op <= C phi(r),
    ||T_j(x,y)||1 <= C phi(r)(1+1_(r<1)r^-2),
    r=d(x,y).

The old universal HS proof used the ordinary single-leg marginal I/d_a for a largest rim leg and a uniform operator bound on the root spoke, yielding C polylog/sqrt(d_a). The previous fixed regular source improvement additionally used its genuine nondegenerate two-leg polar margin; that argument cannot be applied to an arbitrary variable tag. The following angular step instead combines the two available marginal factors for all tags.

## 2. Positive polar factorization permits angular averaging at ONE true normal

Choose a to be the larger of the two actual rim spin dimensions, d_a=A=max(d_a,d_c) (swap their names if required). The squared HS integrand, after applying the operator bounds C phi(r) on the OTHER TWO genuine relative compressed legs, obeys by polar decomposition on a and ordinary Cauchy-Schwarz

    |overlap(x,y)| <= C phi(r)^2 sqrt(U_x(x,y) U_y(x,y)),

    U_x(x,y)=<I_x,(|T_a(x,y)^dagger| tensor Id) I_x>,
    U_y(x,y)=<I_y,(|T_a(x,y)| tensor Id) I_y>.

This identity uses the actual left and right positive polar factors of the same matrix T_a, not a bound on arbitrary entries. The oriented variant has the corresponding dual operators and the identical positive expectations. Indeed for T_a=E_x^dagger E_y, its left absolute factor is (E_x^dagger P_y E_x)^(1/2), P_y=E_y E_y^dagger. The right absolute factor is the left one upon exchanging x,y. The original region/weight f(x) f(y) is symmetric. Applying 2 sqrt(U_x U_y)<=U_x+U_y and then exchanging x,y proves the true squared HS norm upper

    ||B/sqrt(d_u)||HS² <=
      C ∫ dx f(x) ∫ dy f(y) phi(r)^2 U_x(x,y).              (4)

In particular I_y has disappeared from the positive direction average in (4). This is crucial: we do NOT assert two fixed-axis reduced densities of a variable tag are independently maximally mixed.

For fixed x and fixed actual distance r>0, let n be the unit direction of y=exp_x(r n). Its sphere measure is the standard homogeneous H³ polar measure. The actual left positive absolute matrix B_a(r,n)=(E_x^dagger P_y E_x)^(1/2) transforms under the compact isotropy at x by the spin-a representation. This follows directly from the minimal-K intertwining: E_x is a compact-equivariant carrier isometry in the transported frame at x; P_y depends only on the point y because a change of right compact frame preserves the carrier subspace. Conjugating by the isotropy motion of y therefore conjugates B_a by U_a(k). The trace is independent of direction. The stabilizer of the chosen radial direction fixes B_a, so the Haar average on SU2 equals the sphere-direction average. Schur irreducibility gives EXACTLY

    average_n B_a(r,n) = (Tr B_a(r,n0)/d_a) Id_(V_a).

The same holds on a dual compact carrier. This is the genuine angular average of the positive absolute factor in (4), not an average of a general oscillating tensor contraction or an assumed uniform orientation of the whole cap tag. Consequently

    average_n U_x(r,n) =
       (||T_a(r)||1/d_a) ||I_x||².                          (5)

The potentially complicated correlations of I_x between its magnetic legs remain in the single factor ||I_x||².

The physical f(y) depends on the root distance, so one cannot simply take it outside the angular average as a constant. For both actual x and y in the proof ball, the elementary bound phi(s) comparable to (1+s)e^-s and triangle inequality give

    f(y) <= C (1+r)e^r f(x),     0<=r<=2R0.

When f(y)=0 the corresponding contribution is zero. All U_x are nonnegative; we may therefore extend the angular integration to the full sphere at each r, use this bound, and then use (5). The actual relative-distance measure is proportional to sinh² r dr dOmega, so

    ∫_0^(2R0) sinh²r phi(r)^2 (1+r)e^r ||T_a(r)||1 dr
       <= C (1+R0)^5.

Indeed for r<1 the possible r^-2 singularity is canceled by the genuine three-dimensional volume factor, and for r>=1 the exponential e^r is precisely balanced by sinh² r phi(r)^3, leaving at most the degree-four polynomial in r. Thus the angular step costs only a fixed logarithmic-ball polynomial, NO spin power. Combining with (4)-(5),

    ||B/sqrt(d_u)||HS² <= C (1+R0)^5 /d_a
                                       ∫ dx f(x)^2 ||I_x||².

Finally for the original unit invariant I, the actual b-leg density is exactly Id/d_b by compact irreducibility, even if I is any complex superposition of orthonormal tags. Hence

    ||I_x||² = Tr(W_b(x)^dagger W_b(x))/d_b
       <= C min(1,d_b^-1(1+1_(R<1)R^-2)), R=d(o,x).

Here the physical normalized compression has uniform op norm and nuclear norm bounded by C(1+1_(R<1)R^-2), so its squared HS norm obeys that envelope. The unitary op bound supplies the minimum at the origin. The exact radial factor f(x)^2 sinh² R is R² on the ball. Integrating separately at R<=d_b^-1/2, at d_b^-1/2<R<1, and above 1 gives

    ∫ dx f(x)^2 ||I_x||² <= C d_b^-1 (1+R0)^3.

The resulting universal integrated site bound is therefore

    ||B/sqrt(d_u)||HS <= C (1+R0)^4 /sqrt(A d_b).            (6)

Both genuine factors A,d_b enter together, with no independence premise, no local shape constraint and no omitted large rapidity region. The extra d_b^-1/2 is obtained in a different order of the actual norm inequalities from the old separate marginal argument.

## 3. Transfer of (6) to the original all-tag matching synthesis

The complementary direct-sum op bound of the genuine site remains the established C/sqrt(d_u A), with the joint orthogonal multiplicity isometry from full-macro-area-window-operator-bound.md. For each matched pair choose either member in its HS role; its arbitrary normalized invariant-tag vector obeys (6), including arbitrary tag superpositions. The other member acts by precisely the old direct-sum op estimate. Thus the original squared-sum pair synthesis for arbitrary entangled two-tag coefficient vectors holds with the additional factor d_b^-1/2 of the chosen HS member. No new tag-number power appears. The two real matched pairs are disjoint, so their two HS gains multiply. At the third larger-side tag root, retain the original exact recoupled root-block orthogonality and comparison bounds. When root is a fixed LS source retain its proven J^-3/4 root op gain; when the regular source is nonroot select it in the HS role of its pair and keep its already stronger special J^-3/4 *additional* HS gain from spoke-coherent-cap-pressure.md instead of the universal root-spoke gain. On the other pair both choices remain allowed and (6) applies. The ordinary source and arbitrary-variable frontier proof therefore remains fully tensor-compatible.

The previous proof's noncompact tail remains uniform for arbitrary normalized tags: the full fixed magnetic integrand is controlled by the product of ten true phi factors and the five-star exponential normal tail. Restore it after choosing the logarithmic-ball constant sufficiently large relative to the fixed polynomial powers of D (including extra factors from (6) and physical compact tag ranks in an all-tag matrix). This produces the same improved dimension exponents on the unrestricted Lorentzian local vertex with only fixed extra logarithmic powers. It is not a bounded boost cutoff in the transferred dynamics.

## 4. Actual finite physical shell ledger with new local inequalities

Use the already established 59-coordinate local row system of paired-color-shell-tail-pressure (paired-color-shell-tail-replay.py): actual slice and radial logs, h common comparable log H, both physical color counts, radial root/slice cross comparisons, true pair-difference triple counts, exact ordered DAG and endpoint gains G, and symmetric physical weights/counts C. The new row generation does NOT substitute any shape rank counts or change the side identities.

For each actual root and each of its two real matched nonroot pairs, take either member in the HS role. If root-spoke logs of the selected sites are b1,b2, add (b1+b2)/2 to the previous K4 matching base of EACH genuine root comparison row. This is exactly (6) in exponent notation. For the fixed source case, if source is nonroot, select it as HS of its own pair and use its prior fixed source additional gain 3H/4 there, while the other pair gains its selected root-spoke log/2. If source is root use both universal pair gains and add the regular LS root gain 3H/4 as a valid root row, alongside all other applicable comparisons. Existing rows remain true and are retained. We do not add the universal and special source HS gains to each other at a single site.

There is a further necessary, previously unused compact polygon consequence in this all-scale comparison. For any actual cap with nonzero invariant tag its three slice dimensions cannot all be parametrically below the genuine h dimension: the four-spin polygon inequality gives d_h<=d_m1+d_m2+d_m3, hence at least one slice log m_i>=H-O(1), similarly one n_j>=H-O(1). This follows for every true admissible tag, not only regular ones. Split into these genuine alternatives (with overlaps permitted, bounded O(1) rounding absorbed in the final constants). For the source all m_i=H+O(1), and g_mi=0 because the source color list is fixed. Only the outgoing polygon alternative is needed there. The weak sums of the logs >=H are also valid and included. All other original local rows and physical counting remain unchanged, including the radial-order branches. Since outer ranks 1,3 have identical incidence-degree cost, the three radial orders up to reversal cover all six physical orders. In the ordinary case the entire local row set and objective is invariant under exchange of the two caps, so the six choices i<=j cover the full nine incoming/outgoing polygon choices. For the source case all three outgoing choices are included separately.

Using precisely these true rows, 18 ordinary leaves and 9 source leaves give the following exact rational inequalities on the COMPLETE 59-coordinate ledger:

    G-C >= (5/4) H           (ordinary all-tag whole operator),
    G-C >= (55/24) H         (single regular fixed source).

The certificate generator's exploratory LP is not a proof: the independent replay below checks exact nonnegative Farkas multipliers for every leaf, the original true physical row membership, all 59 signed coefficient equalities including fixed-source equations, and the explicit finite cover of cases. Nothing in this comparison depends on numerical sampling of the physical group integrals.

Sum the exact margins over the true original 24 cells, yielding 30H and 55H respectively. The previous independent exact all-log coercivity of paired-color-shell-tail.md still applies because all its rows remain and source-count constraints only reduce the actual count. Blend a fixed arbitrarily small positive weight of that coercive inequality with each new uniform margin. This leaves any requested epsilon exponent loss and supplies a strictly positive multiple of the maximum of all genuine cap/radial ordinary logs. The fixed number of comparison-log bins below that maximum is polynomial; the remaining infinite dyadic sum is geometric. The original true all-tag ordered DAG, radial/slice count row/column Schur, and fixed-source L² counting are unchanged. This gives (1)-(2) for the COMPLETE originally signed transfer, with absolute control over grouped physical shells and every genuine side-tag identity carried out before the shell estimate.

## 5. Consequences for the actual previously specified regular geometric source

The actual matched family retains its independently proven nonmacro bivalent diagonal pressure lower c J^-48. Set S=T_h/rho_h. It is the original complete self-adjoint contraction; no angle cutoff, intermediate spin projection, replacement transfer or measured regular-color process appears in S^k. For any integer k>=1, including k increasing arbitrarily with J,

    ||S^k X|| <= ||S X|| <= C_epsilon J^(-7+epsilon) polylog J.

Every genuine target unit cap Y, including an arbitrary nonregular/nonmacro or geometrically matched regular cap, has true full amplitude |<Y,S^k X>| bounded by the same quantity. Its full outgoing norm-square is O(J^(-14+2epsilon) polylog J). For the true entire spectral projector E_q onto |lambda(S)|>=q>0, spectral calculus gives

    ||E_q X||² <= q^-2 ||S X||²
                 <= C_epsilon q^-2 J^(-14+2epsilon) polylog J.

This includes the positive principal projection at +1 and every fixed relative near-principal threshold; the established previous nonzero regular cross amplitude and positive spectral floor at very small lambda are compatible with this result. Crucially, prior one-regular-source regular-output suppression by itself left all-depth return via complementary sectors open. Here the FULL first output measured only by its genuine Hilbert norm already vanishes, so no possible subsequent actual unmeasured sequence can restore an order-one response from this EXACT prescribed single-color regular product ray under the same true scalar-pressure normalization.

This is not a statement that arbitrary incoming coherent superpositions across many different colors vanish. For a normalized superposition of N distinct input color lists with one actual such regular ray each, the elementary bound extends only with a factor sqrt(N); any fixed N<=J^(14-delta) with delta>0 still gives suppression after choosing epsilon small, but a conventional 36-color coherent-width product box may contain substantially more possibilities. The complete leading rho exponent, a physical choice of continuum normalization, and principal occupation of those more general genuinely geometrical incoming packets remain open. The raw unscaled original transfer adds the distinct pressure power rho_h^k. No inference about all of LQG's viability or all semiclassical boundary conventions is made.

## 6. Independent exact verification and scope

angular-spoke-pressure-replay.py reconstructs the prior exact paired-color 59-coordinate rows, adds the actual root-spoke/HS rows of section 4 and the actual compact polygon alternatives, then checks 27 nonnegative rational witnesses without any optimizer. Each witness checks the signed identity across all 59 true coefficients, and the exact cleared native packed rows/records are reproduced in AngularSpokePressureRows.lean and the three AngularSpokePressureCert leaves. The original physical two-cap order symmetry and outer-rank reversal cover the alternatives explicitly above. The new angular integration (4)-(6), actual direct-sum/tag orthogonality and complete shell convergence are analytic proofs, not presented as a fully kernel-formalized Lorentzian analysis merely from the integer leaves. The result resolves the conditional fixed-regular-source whole-output issue under the actual matched-pressure convention, while leaving the true full pressure's sharper lower and broader geometry dynamics as research problems.
