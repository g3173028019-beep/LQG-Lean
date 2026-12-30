[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A polynomial lower for the exact geometric LINEAR SPAN projection, from genuine degenerate boundary limits of the same regular metric family

The exponential regular-ray Gram projection certificate of uniform-star-geometric-gram-weight.md is strengthened to a polynomial lower on the LINEAR SPAN of the same nearby regular metric rays. This does **not** strengthen the previously estimated probability of observing any single regular macroscopic metric. The mechanism explicitly uses limits of exact area-matched regular metrics that become degenerate outside the macroscopic regular neighborhood, retained in the finite-dimensional span by analytic identity. Consequently it makes particularly clear why a projection onto a coherent geometric span cannot just be read as occupancy of regular classical geometries. No internal colour, shape or norm projection is inserted into the original Lorentzian amplitude in the proof.

## 1. True degenerate limits of the actual regular physical cap family belong to its linear span

Fix ordinary integer b and the actual matched equator a_e in the previous uniform spin family, together with the original bivalent source. At fixed finite labels let G_b be the complex linear span of its regular globally matched full reflected metric rays in any of the nearby all-acute two-modulus open neighborhoods from uniform-star-two-shape-moduli.md. The actual finite-dimensional cap block implies G_b is closed. The raw coherent metric ray representative is analytic on the connected all-acute area-metric family (remove its nonzero scalar normalization); any linear functional vanishing on the chosen regular neighborhood therefore vanishes on its connected all-acute analytic continuation. Thus the full rays along the same exact physical metric family at arbitrarily small but positive middle axis length still lie in G_b, even when their volume is no longer uniformly macroscopic. We use this for a limit of exterior test states at the exact same spin labels, not for an analytic deformation of an EPRL matrix element.

Write l=L/2, R=b/l, d=lambda l with fixed real |lambda|<=1/4, and retain the acute root. The exact outer coordinates as in uniform-star-geometric-span.md are (U,V,d) and (U,-V,-d), with U²+V²=R² and V>0. The acute root and the exact face norm give

    a²=l² V²+U²(d²+V²).

Putting k=a/b, x=(V/l)² and h=l⁴/b², this is exactly

    k²=lambda²+x+h x (1-lambda²-x).

The acute branch has h x=V²/R²<1/2. Rewriting the right as lambda²+x(1-h x)+h x(1-lambda²) shows k²>=x/2, hence x stays bounded at fixed spin ratios as l→0. It follows that V/l→sqrt(k²-lambda²)>0, while l U→b. For each actual matched e the geometric normal formulas of the previous proof therefore tend to

    n_a,+ = (0, lambda/k_e, -sqrt(1-lambda²/k_e²)),
    n_a,- = -n_a,+,
    n_b,+ = (0,1,0),    n_b,- = -n_b,+.

Here k_e=a_e/b remains in the fixed compact positive ratio box. In particular the two pair directions have dot u_e(lambda)=lambda/k_e. They are uniformly nonparallel on the fixed lambda interval. All four face normals still close, but the regular tetra volume tends to zero; we explicitly do not call these limiting rays regular. They are true limits of the actual globally matched full cap branch with the same sixty spin labels.

Under the ordinary compact invariant dual on each opposite pair, the normalized LS projection of this limiting raw four-leg coherent product is

    w_e(lambda)=Tw(P_(a,n_e) ⊗ P_(b,m_e)) / ||Tw(P_(a,n_e)⊗P_(b,m_e))||_HS,

where P is the genuine unit spin coherent rank-one projector and Tw is the actual simultaneous SU(2) conjugation average. The identification is unitary up to the standard irrelevant phase: opposite coherent legs are exactly a projector in the V_j tensor dual V_j realization, and compact invariance is its ordinary averaged projection. This limiting projection is nonzero (the twirled positive rank-one product still has trace one), so its normalization is continuous. Taking the actual paired dual ray at each of the five internal matched edges and the corresponding reflected cap gives one limiting full ket z_b(lambda) for each lambda. It belongs to G_b as just proved by finite-dimensional linear closure, although it is not a member of the uniformly regular neighborhood itself. All states here are actual spin-network invariant tags; no new core operator or evolution rule is defined.

## 2. Genuine L² Lorentzian crossing symbol to actual limiting-ray overlaps

Use the PREVIOUS proved true uncut crossing operator result of uniform-crossing-star-spectrum.md. For fixed real finite gamma and the actual a,b macro boxes, set A_(a,b)=d_a² d_b² X_(a,b). It satisfies the established globally uncut limit

    sqrt(d_a d_b) || A_(a,b) - c_gamma² Q_(a,b)(G) ||_HS → 0,

where Q is ordinary coherent quantization on the two direction spheres and G is the genuine geodesic four-vacuum-link integral there. It is rotation invariant, in L², and has strict uniform positive lower G>=16 phi(2)^4 almost everywhere, obtained by restricting all four real geodesic parameters to [-1,1]. The input used here is the established full Lorentzian vector theorem, NOT an expansion on a finite virtual-spin window.

For an arbitrary matrix M on the actual V_a tensor V_b put its normalized coherent expectation symbol

    S_M(n,m)=d_a d_b Tr[(P_(a,n)⊗P_(b,m)) M].

Rank-one Cauchy and the true product coherent resolution of identity imply

    ||S_M||_L²² <= d_a d_b ||M||_HS².

Indeed |<xi,M xi>|²<=<xi,M†M xi> for the same unit product spin ray xi, then integrate its projector, whose average is I/(d_a d_b), and restore the displayed normalization. The exact Berezin symbol of Q(G) is (K_a⊗K_b)G, with the true compact coherent Markov kernels K; they converge jointly in L² to the identity by the previous symbol theorem. Consequently S_A→c_gamma² G in L². These functions are simultaneous-rotation-invariant, so the L² measure in u=n·m is ordinary du/2 on [-1,1]. This convergence does not claim pointwise control of the symbol at any single argument.

Let g0>0 be a uniform strictly positive lower for c_gamma² G. For each actual e the bad set of u where |S_A(u)|<g0/2 has measure tending to zero by the L² convergence and Chebyshev. This is uniform in the growing fixed-ratio macro boxes (the previous joint theorem holds along arbitrary sequences with min(a,b)→infinity). Pull these bad sets back to lambda via the explicit u_e=lambda/k_e, whose derivative 1/k_e is uniformly bounded above and below. For all the seven actual matched edges of R their union has shrinking measure in the fixed lambda interval; for all sufficiently large J the common good set Λ_J thus has at least half that interval's length, uniformly for every allowed integer b. For EVERY lambda in this good set, each of the actual normalized coherent evaluations has |S_A(u_e(lambda))|>=g0/2.

The true Hilbert-Schmidt normalization of the limiting raw twirled ray T=Tw(P_a⊗P_b) obeys ||T||_HS comparable to J^(-3/4), uniformly in these directions. Its squared norm is the actual Haar integral of the two compact projector matrix coefficients:

    ||T||²=integral_SU2 |<a,n|g|a,n>|² |<b,m|g|b,m>|² dg.

The upper follows from the same two-nonparallel-ray Haar sublevel volume bound used in the preceding metric Gram certificate. The lower follows from the ordinary Haar ball of radius c/sqrt(J) around the identity: the two positive projector overlaps are bounded below by a positive constant there, and volume is comparable to J^(-3/2). This normalization has no oscillatory cancellation.

Because X is invariant under Tw, the exact normalized local overlap is

    |<w_e(lambda),X_(a_e,b)>|
      = |S_A(u_e(lambda))| / [d_(a_e)^3 d_b^3 ||T||_HS]
      >= c_gamma J^(-21/4)                        (1)

on the good set. Notice the use of the L² symbol estimate and positive-measure choice of lambda; merely invoking Hilbert-Schmidt convergence and evaluating at one singled-out coherent projector would not justify (1).

The genuine minimum-cut original half Kraus amplitude formula in uniform-middle-star-full-propagation.md is valid for any paired exterior tag rays at these fixed labels, not just nondegenerate ones. Using (1) in its positive f=g=0 lower gives twelve factors J^(-21/4), with the same total actual half face weights J^6 d_b^9 comparable to J^15. Thus the actual half lower is J^(-48), and the ENTIRE original one-band coefficient on each of these limiting full mirror kets satisfies

    α(lambda)=<z_b(lambda),T_h u0> >= c_gamma J^(-96)>0.         (2)

All other true half radial and shape histories remain in the nonnegative internal sum, and the whole unmeasured outer CP sum is retained. This is a lower on the original full actual amplitude, not a semiclassical vector-geometry saddle.

## 3. A well-conditioned polynomial Gram certificate within the regular metric LINEAR SPAN

The same exact compact Gram argument applies to these limiting tags even though their tetra volumes vanished, because the TWO independent pair axes n,m stay uniformly nonparallel. The actual numerator <Tw(P_n P_m), Tw(P_n' P_m')> is a true SU(2) Haar integral of the product of two projector overlaps and has no chosen magnetic component. For every compact rotation the squared two-axis discrepancy is at least c|u-u'|² (compare their invariant dot products), and its small discrepancy sublevel has Haar volume <=C r³ by the actual two-nonparallel-vector rotation comparison. With the previously proved J^(-3/4) normalization on each Tw vector, the whole actual normalized compact overlap is consequently <=C exp(-c J |u-u'|²). At any one of the real matched edges u_e=lambda/k_e, so the full mirror cap Gram obeys the uniform bound C exp(-c J |lambda-lambda'|²) (all its remaining normalized factors cost at most one).

Pack the positive-length good set Λ_J by lambda points separated by M/sqrt(J), M fixed sufficiently large. One-dimensional interval packing gives N>=c sqrt(J) true limiting full cap test vectors, and off-diagonal Gram row sums <=1/2 by summing the Gaussian over separated intervals (the same prior true exterior Gram argument, now in one dimension). All these normalized physical vectors belong to the REGULAR metric linear span G_b by section 1. Take the actual unmeasured full outgoing vector T_h u0, and apply the genuine Gram variational certificate to their overlaps (2). It gives

    ||P_Gb T_h u0||² >= (N mu_J)^2/(2N)
                       >= c_gamma J^(-383/2),    mu_J=c_gamma J^(-96).

Different b labels occupy genuinely orthogonal complete colour blocks. Summing over the actual Theta(J) values,

    ||P_Gstar T_h u0||² >= c_gamma J^(-381/2).                      (3)

This is a polynomial lower on the projection to the complex linear span of nearby regular length-matched metric LS rays. For a normalized original outgoing vector divide by its actual norm squared (or use ρ_h² as denominator upper). It strengthens the preceding exponential lower for this linear span. It does NOT strengthen the actual REGULAR-ray individual overlap lower to a polynomial rate, since our packed test vectors in (3) use degenerate limits, and their representation as linear combinations of regular metric rays may be extremely ill-conditioned. It does not imply principal spectral weight on regular geometry, and is consistent with the previously established total normalized direct macro uniform-colour-family suppression O(J^-3 polylog J). Indeed this is a rigorous reason a linear geometric span projection alone cannot certify regular semiclassical occupancy. The actual regular-ray positive transmission and unmeasured odd/even curvature bridge remain independent results.

Verification: UniformStarPolynomialSpanWeight.lean records the exact squared-area collapse identity, bounded scaled transverse variable, and physical polynomial exponent ledger. Stock Lean 4.37.1 verification is pending due read-only environment. The crossing-symbol L² theorem, real coherent identity and actual full CP noncancellation are previously established; their new application to this degenerate-limit geometric span and Gram projection is fully specified above. No whole build, new numerical EPRL cutoff or modified model is used.
