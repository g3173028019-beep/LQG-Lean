[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine finite-J complementary large-exterior sector with slowly growing physical radials is negligible at the matched pressure scale

This is an independent upper for part of the original complementary block outside the positive-power window. It uses **only original finite-high-spin integrated K5 operator bounds, the actual compact side Gauss conditions, and the uniqueness of the physical equal-area perfect matching**. It does not use the limiting geodesic kernel, its rerooted all-charge estimate, or a tail bound obtained by exchanging the J→∞ limit. On the nominal curved pointwise-reflected equator with the true 16 equal/20 strictly separated adjacency pairs, fix physical ħ/conventional real γ and the reference large scale J. Let T_h^{≤K} be the actual partial sum of the original one-band transfer over all fourteen ordinary longitudinal physical spin DIMENSIONS d_r≤K, retaining every shared compact tag and every original noncompact integral. (This is a partial sum, not an alternative transfer, and need not be positive.) Let P_{J,L} be the genuine exterior projection on all ordinary unmatched dimensions ≤L in the original physical cap Hilbert spaces, with all actual matched deviations and all shapes.

For 1≤L≤J and 1≤K≤c_0 J with a fixed sufficiently small c_0, the result is

    || T_h^{≤K} − P_{J,L} T_h^{≤K} P_{J,L} ||
        ≤ C (1+K)^82 J^(−48) L^(−1/2) log(2+J)^72.       (1)

The exponent 82 is deliberately a conservative explicit count; no optimality is claimed. In particular at L=⌊J^λ⌋ and K=⌊J^κ⌋ for any 0<λ≤1 and 0<κ<λ/164, the selected true ORIGINAL complementary block, including both cross windows, is o(J^−48). If K=1 this is the entire original radial-zero summand D₀ outside that exterior budget. No positivity argument for other radial terms is needed. This does not bound the remaining full transfer terms with radials larger than K. Thus the remaining possible contribution to the unrestricted pressure outside the known power window must be in a sector where an ordinary exterior dimension AND at least one longitudinal dimension grow jointly; small, fixed, or sufficiently slowly growing radials cannot supply it by themselves.

## Real equal-area graph has exactly one perfect matching

Use the actual nominal reflected curved h of matched-h-full-pressure.md. Its 24 link triangles are the strict chains of singleton, rank-two set and triple on four bits. For the R half use the actual metric (g=I-101 nn^T/4200), n=(2,−2,5,3), and copy the intrinsic area to the reflected flag interchanging bits 0 and 1. The known exact adjacency census is 16 equal-area edges, namely every one of the twelve rank-(1,3) edges and two of each other rank type, with the other twenty strictly different. Positive exact areas and strict differences survive physical integer rounding with a fixed lower separation c_sep J on the latter for fine J. The area test in the companion Lean file uses the SAME integer-scaled squared lengths

    4200 |δ|² − 101(n·δ)²

and Heron polynomial, reflecting the non-R half before evaluation. It reconstructs the actual 36 edges and 24 flags, not a model adjacency graph.

There are four equality components that are four-vertex paths and four components that are single edges: this follows by inspecting the exact equal-edge list, with each additional equal edge joining two distinct nominal matching pairs. On a four-vertex path both leaves force the two end edges of its only perfect matching. Every single edge is forced as well. Equivalently the Lean finite certificate enumerates all actual perfect matchings recursively by first remaining flag and possible equal incident edge, removes that edge's other flag, and checks that exactly ONE list survives, containing only the twelve designated rank-(1,3) edges. This proves that merely switching to a different all-bivalent matched route does not furnish a competing macroscopic branch of this fixed h. Any other h family with the same designated pairs, unique equality perfect matching and positive separation on every unequal adjacency also obeys the proof below. No equality graph assumption stronger than uniqueness is used.

## True Gauss forces a nonmatching large colour to pay a second-largest lateral factor

For a fixed actual input/output slice label pair m,n and genuine radial assignments r contributing to the selected sum, use **dimensions** throughout. For every one of the 36 physical side edges define z_e=max(d_(m_e),d_(n_e)). At a flag t let B_t≥M_t≥S_t be its three z_e in decreasing order (not their dyadic approximations); declare a deterministic ordering of ties. The direct equator dimension H_t satisfies c_h J≤H_t≤C_h J. The true compact cap polygon inequality gives B_t≥H_t/3; it also gives for any dominant lateral e at t

    |z_e−H_t| ≤ 2 M_t .                                (2)

For the latter choose the actual cap (m or n) attaining z_e; its other two dimensions are each ≤M_t. The exact spin polygon inequality converted to dimensions gives the displayed (enlarged) bound. Both statements are independent of the side tags and do not require a lower bound on any of the other exterior spins.

Take η>0 smaller than 1, c_h/6 and c_sep/4. If M_t<η J at EVERY flag, each flag has a unique dominant edge with B_t≥c_h J/3>ηJ. Since the dimension z_e is shared at its other physical incident flag, that flag must also have e as its dominant edge, or its second-largest would be ≥ηJ. The selected dominant edges therefore form a true perfect matching. By (2) the two h's along every selected matched edge differ by <4ηJ, so this matching can use only equal-area edges of the actual equator. The uniqueness proved above forces precisely the nominal matching. Every unmatched edge is then among the two smaller dimensions at both its incident flags.

Define L_actual=max_(24 genuine unmatched e) z_e, and M_* = max_t M_t. The preceding argument yields the following bound for EVERY allowed physical pair of slice lists (whether exterior color scales are comparable, very unequal, or huge):

    M_* ≥ c min(L_actual,J).                           (3)

Indeed if all M_t<ηJ then M_*≥L_actual, otherwise M_*≥η J≥η min(L_actual,J). Also if L_actual≫J then at each incident flag of an unmatched edge attaining it, B_t≥L_actual. The matched dimensions themselves are ≤C J+2L_actual by the same genuinely summed cap polygon constraints when solving for a matched color: the other two lateral faces of each cap are unmatched. Thus the largest actual exterior dimension of any such pair is O(J+L_actual). This is a necessary true color-geometry statement, not an assumption of bivalent intertwiners in the large-exterior domain.

## Original integrated K5 all-five-tag estimate on the actual finite ten labels

Recall the full original integrated K5 2|3 operator bound in full-macro-area-window-operator-bound.md. With a choice of root and complementary opposite matching u,v among the other four vertices, the norm of the entire tagged tensor flattening is bounded by

    C log^3(2+D)/(d_u d_v sqrt(A1 A2 A3 A4)),

where A_i is the larger of the two genuine rim dimensions incident at that nonroot site and D is the largest of all ten true physical labels. The estimate is valid at arbitrary finite dimensions, including zeros and noncomparable labels, before taking a macroscopic cap window. Its integrated group tail has already been restored. Keep the actual complete physical tag flattening: the small side is the pair containing A (or B), and the corresponding selected side. The root belongs to the three-tag side. No count on cap shape dimensions is introduced. A precise one-side bending bound on the real two-layer graph will be used below.

At a particular flag, call the nonroot side sites corresponding to B_t,M_t respectively C_b,C_j, and root the full vertex at the remaining side C_s. The other two sites are true source A and target B. Choose the opposite matching A–C_b and B–C_j (or its reversed A/B choice). This separates the two cap tag legs in the physical 2|3 flattening. In the first choice the upper is

    C log^3(2+D) /
    [d_(m_b) d_(n_j) sqrt(max(H_t,d_(m_j)) max(H_t,d_(n_b))
                           d_(n_b) d_(m_j))].           (4)

Indeed at each of the two side sites the other rim includes the stated n_b or m_j respectively; the additional genuine radial rim can only increase its maximum. The corresponding reversed formula follows by interchanging m and n. All actual ten dimensions, including the nonzero radial link colors, were used in the original site estimate; (4) simply uses smaller allowed maxima in two slots to obtain an upper. It does not set any radial label to zero.

The physical side tetra polygon gives |d_(m_e)−d_(n_e)| ≤ d_(r_u)+d_(r_v)−2 ≤ 2K for every actual e, even matched. For K≤c_0 J take c_0 small relative to c_h so at the largest lateral B_t≥c_h J/3 both d_(m_b),d_(n_b) are comparable to B_t with constants independent of K. Also max(H_t,d_(m_j)) is comparable to max(H_t,M_t) because their difference is at most 2K while H_t≥c_hJ. These comparisons hold on the actual finite-J sector, not just in a limit. Choose the matching orientation whose j-lateral **larger** copy M_t is in its matching-edge denominator d_(n_j) of (4); if the larger is m_j choose the reversed A/B formula.

Distribute the true global half-face factor sqrt(prod d_m prod d_n) among the two flags incident at each edge, so each flag supplies its three factors (d_(m_e)d_(n_e))^(1/4). For the largest lateral the resulting factor after its two denominator occurrences is ≤C B_t^-1. The second-largest lateral contributes exactly

    (d_(m_j) M_t)^(1/4)/(M_t sqrt(d_(m_j)))
         = d_(m_j)^(-1/4) M_t^(-3/4)
         ≤ (2K+1)^(1/4) M_t^(-1),

because M_t≤d_(m_j)+2K≤(2K+1)d_(m_j) (all dimensions≥1). The third true half-face factor is ≤sqrt(S_t)≤sqrt(M_t). Keeping the remaining two true macroscopic maxima in (4), the weighted local norm bound is therefore

    ≤ C log^3(2+D) (2K+1)^(1/4) M_t^(-1/2) /
             [ B_t sqrt(max(H_t,B_t) max(H_t,M_t)) ]
    ≤ C log^3(2+D) (2K+1)^(1/4) J^(-2) M_t^(-1/2)
             max(1,B_t/J)^(-3/2).                        (5)

Here the last comparison uses B_t≥c_h J/3. This precise orientation choice is essential to the quarter-power radial cost: putting the SMALLER copy of the second-largest color in the matching denominator loses the stronger bound. Either opposite matching gives a valid full five-tag 2|3 flattening: the small-side pair containing the source (or target) merely changes which ONE physical side tag must be bent in the parity orientation below.

## Full actual low-radial partial operator, counting no shape block dimensions

At fixed original radii use the actual even/odd flag parity graph: every adjacent flag swaps two consecutive permutation positions, hence every shared physical side is between one even and one odd flag. Orient ALL side-tag wires even→odd. Every external source A goes into its flag and every target B comes out. At an even site the full required local map is A→B+C+D+E. Choose the proven 2|3 flattening with A and one chosen side X on the small side; its opposite matching pairings implement either of the two orientations in (5). The full map is obtained by bending the single compact X-tag leg onto the output. For any true operator U:H_A⊗H_X→H_Y of norm M, this bending has norm at most sqrt(dim H_X) M: with a genuine orthonormal basis e_i of H_X, its value on a vector a is the Hilbert-direct-sum vector of U(a⊗e_i), whose squared norm sums to at most (dim H_X) M²||a||². The actual physical dual unitary identification on X changes no norm. At an odd site the required local map is A+C+D+E→B; the dual bound uses B and one chosen side X on the smaller side of the same physical 2|3 split, bending that one tag in the opposite direction. Again both opposite pairings in (5) are available. This is a bounded paid-for index bend, NOT an unjustified norm-preserving partial transpose.

Each actual side invariant has dimension ≤min(d_(r_u),d_(r_v))≤K: couple its two radial and two exterior factors; the radial tensor pair contains at most min(d_r1,d_r2) irreducible ranks, each multiplicity one, and each surviving pair coupling gives one compact invariant. Thus the bend costs at most sqrt(K) per actual flag, or K^12 globally. Now all even flags act in parallel, then all odd flags consume their actual incoming side tags; the physical side identity and basis/dual isometries cost one. This two-layer operator contraction bounds the genuine full cap operator norm by the product of local norms even for entangled shapes/side tags. In particular there is NO K^36 independent side-tag summation and no extra dimension of the full cap shape blocks. The fixed radial tuple's operator block norm between the two complete exterior color lists is bounded by

    C (1+K)^(12+6) log(2+D)^72 J^(-48)
        [prod_t M_t^(-1/2)] [prod_t max(1,B_t/J)^(-3/2)],

where the quarter-power per cell costs (1+K)^6. The whole signed tag network is contracted first; no assumption of positive terms or diagonal shapes is needed.

Use (3) and the occurrence of B_t≥L_actual in the far-exterior regime. If L_actual≤J but ≥L (L≥1), the product is ≤C L^(-1/2) and D≤C(J+L_actual+K)≤C'J. If L_actual>J, the product is ≤C J^(-1/2)(L_actual/J)^(-3/2) while log(2+D)≤C log(2+J+L_actual). The function R^(-3/2)(1+log R)^72 is bounded on R≥1, so throughout L_actual≥L the uniform upper is C L^(-1/2) log(2+J)^72. This step retains the true unbounded exterior sector in the block norm, not a finite count of its bins.

Now include all actual radial assignments with dimensions ≤K and the fourteen ordinary radial face dimension weights: their total cost is at most C K^28. There is a physical row and column count even on the infinitely large exterior space. At each of the 36 genuine side edges |d_n−d_m|≤2K, hence at fixed m at most (4K+1)^36 possible output LABEL lists, and the same for fixed n. This is uniform no matter how large their absolute spin labels are. Since the proof was for the norm of each whole cap-shape block, the ordinary operator-valued Schur bound on maximum row and column sums of these nonnegative block norms costs at most C K^36, with no intertwiner multiplicity. Requiring at least one of the two ordinary lists to lie outside P_{J,L} only removes allowed terms from these Schur sums. The resulting cost is K^(6+12+28+36)=K^82 and proves precisely (1), including the two cross windows and the outside-to-outside block. We do not treat projections after each propagation band as actual unmeasured powers.

If K=1, the selected term is exactly the known positive physical D₀ with both original exterior lists equal; the row/column bounds may simply be replaced by a block-diagonal supremum. The same proof with K^0 yields the stated D₀ finite-J complementary norm. At growing K, no monotone domination of the original full signed radial sum by this partial sum, or of this partial sum by D₀, is claimed. The theorem only excludes one genuine sector of the unknown full complement.

**Verification boundary.** The new focused FiniteJSmallRadialComplement target certifies the true reflected nominal equator matching uniqueness, the cleared fourth-power weight comparison, and the safe exponent count with a nonempty polynomial wedge κ=λ/172. The original integrated finite-J K5 operator bound is the prior exact analytic theorem with its noncompact tails already restored. The above cap Gauss argument, actual site flattening, true side-tag contraction and full row/column norm bound are analytic. There is no reliance on the limiting low-geodesic approximation. Radial dimensions above J^κ when at least one ordinary exterior dimension exceeds J^λ remain unbounded and are NOT controlled by this new bound; the original unrestricted finite-J pressure coefficient thus remains open.
