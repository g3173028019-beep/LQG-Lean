[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All-equator weighted norm summability from actual partial matchings in the original Lorentzian EPRL native cell

This addresses the fully hierarchical nonmatched conserved colors, not the previous exactly matched growing chamber. The uniform original all-h norm bound in continuum-eprl-full-box-operator.md can be improved to a genuinely summable family over all 24 independent h dimensions, even with their full physical dimension weights and a common positive product moment. The new gain uses partial matchings selected by the actual compact cap polygons but imposes no matching on the dynamics, no reflection and no geometric closure conditions.

## 1. A necessary partial dominant matching for every actual compact cap

For one fixed actual conserved color tuple write d_t=d_(h_t), t over the 24 original flags. Let G be the unchanged adjacency graph of these flags across their 36 physical shared side tetrahedra. Use every graph matching M, including the empty matching; a matching is a subset of actual edges with no common endpoint. Define the nonnegative integer defect

    D_M(h)=max(1, max_(t unmatched in M) d_t,
                       max_(e=tt' in M)|d_t-d_t'|),
    D(h)=min_(M genuine matching in G) D_M(h).

An empty maximum contributes zero. This is a finite scalar function of the actual equator colors, requiring no nominal matching or fixed hierarchical scales. D(h) can be one even when all h are huge in exactly paired configurations; it is the cost of covering large h by close actual neighboring equator colors. We do not assume the minimizer gives a physical cap or a dominant pressure contribution.

In any nonzero source physical cap color list let B_t be the largest of its three ordinary side dimensions, M_t the second-largest, and M2=max_t M_t>=1. The normalized true compact polygon in dimensions directly gives, for the two other lateral dimensions u,v,

    d_t<=B_t+u+v,   B_t<=d_t+u+v,
    |B_t-d_t|<=2 M2.

These are weakened dimension forms of the actual spin polygon, with no missing parity assumption. Select precisely those actual side edges of this source cap whose shared dimension B exceeds M2. Such an edge is necessarily the unique dominant at both incident flags: if two of these edges occurred at one flag its second-largest dimension would exceed M2, contradiction. Therefore the selected edges are a true partial matching M*. At each incident flag their dimension is B_t, so on one selected edge |d_t-d_t'|<=4 M2. At a flag that is not selected all its three lateral dimensions are <=M2, hence the true polygon gives d_t<=3 M2. Together,

    D(h)<=D_(M*)(h)<=4 M2.                          (1)

This holds for EVERY actual input color list, with every true intertwiner tag. The target list has the same independent necessary property. It applies even if many h are zero or their sizes differ by arbitrarily many dyadic levels. It never insists that all high flags share the earlier nominal rank1--rank3 matching.

## 2. A new genuine arbitrary-h whole-shell suppression

Use exactly the original normalized all-color mixed-side operator, with its independent local role rows, true side and cap Hilbert maps and 216 exact strict branch certificates of mixed-side-full-pressure.md. For a local flag the dimension logs of its three source lateral colors sum to a quantity q_t(m)+log d_t. Since B_t>=d_t/3 and its lowest dimension is >=1, q_t(m)>=log M_t-log 3; in particular every cap surplus is bounded below by -log 3. The target surplus has the same properties. Let Q_band be the genuine physical sum of the local strict surpluses over all 24 flags, including every actual radial log with its degree four or six. Equation (1) and these preceding surplus bounds prove

    Q_band >= log_2 D(h)-C0.                          (2)

This is an additional uniform coercivity independent of the largest equator dimension or any differences in macro area ratios. It does not come from summing a guessed finite number of h matchings in the amplitude.

Write H=max_t d_t and ell=log2 H. At one actual source/target/radial dyadic shell tuple B let s be the maximum of those genuine independent ordinary side and radial logs. The already proved all-h cutoff estimate in continuum-eprl-full-box-operator.md gave independently Q_band >= (s-ell)_+-C0: an escaping ordinary dominant dimension contributes its excess over H and an escaping radial already has its incidence power, while all other cap surpluses are bounded below. Average these two legitimate bounds. The exact local coefficient G-C >=2 h_log+Q/96, summed over the real 24 flags, therefore implies, with nu=1/192,

    2^(-Q_band/96) <= C D(h)^(-nu) 2^(-nu (s-ell)_+).

In the true local proof one permits a freely small power delta>0 from the severe normal cutoff and complementary spherical frame, together with fixed polynomial logs. Let b_(h,B) denote the resulting **positive** upper on the sum of the actual fixed-radial-history operator norms in this shell, after every true compact tag contraction and the direct-sum Hilbert color maps. This is the same majorant used in the previous all-h norm proof. Up to the fixed bounded dyadic rounding slack, the new upper is

    b_(h,B) <= C_delta [prod_t d_t^-2] D(h)^(-nu)
          2^(delta max(ell,s)) (1+ell+s)^B0
          2^(-nu (s-ell)_+).                        (3)

The true independent radial weight and count are already included in the local cost. The operators at the actual ordinary input/output color boxes are entire Hilbert direct sums; their individual ordinary color values are NOT separately counted as independent scalars. At fixed actual radial assignment no cancellation between distinct assignments is required for (3). The total number of possible shell tuples at a maximal s is polynomial in 1+s, since there are only the fixed 36+36+14 physical dimension logs.

For any fixed sufficiently small p>=0, summing (3) after multiplication by 2^(p s) and choosing delta<nu-p yields

    sum_B 2^(p s(B)) b_(h,B)
        <= C_(p,eps) H^(p+eps) [prod_t d_t^-2] D(h)^(-nu)    (4)

for arbitrarily small fixed eps>0. To check the exponents, for s<=ell use 2^(p s)<=H^p, the normal power H^delta and a polynomial in 1+ell. For s=ell+u>ell use 2^(p s)=H^p 2^(p u), the power H^delta 2^(delta u), and the remaining geometric factor 2^-nu u. Choose delta sufficiently small after eps is fixed so that the polynomial in 1+ell is absorbed in H^(eps-delta); the u sum remains absolutely convergent since p+delta<nu. Thus (4) restores every actual normal and radial shell and every ordinary exterior size with the physical cap map intact. In particular without p, the true arbitrary h operator norm is bounded by

    ||T_h|| <= C_eps H^eps [prod_t d_t^-2] D(h)^(-nu).

This is strictly stronger than the previous all-h bound whenever no close partial matching covers the high flags; it does not force a high-spin decay beyond the area product in genuinely nearly paired hierarchies.

## 3. Actual weighted summation of all 24 independent h dimensions

We now sum over the actual h labels themselves, not merely take their supremum. The standard independent full dimension factor prod_t d_t is allowed, although the single cube transfer treats h as persistent external equator colors and does not insert that factor on each occurrence. We prove the stronger joint original positive-majorant statement: for a fixed p>0,

    sum_(all h) [prod_t d_t^(1+p)]
         sum_B 2^(p s(B)) b_(h,B) < infinity.                 (5)

It suffices by (4) and H^(p+eps)<=prod_t d_t^(p+eps) to show summability of

    [prod_t d_t^(-1+t0)] D(h)^(-nu),
    t0=2p+eps,

with 0<t0<1/2 and 24 t0<nu. Exactly these strict small constants can be chosen, for instance p=eps=1/27648, so t0=1/9216 and 24 t0=nu/2. This small exponent is a rigorous uniform moment, not an assertion of any optimized value or actual physical anomalous exponent.

For clarity fix any actual graph matching M and R>=1. The condition D_M(h)<=R limits each unmatched dimension to <=R and each matched pair x,y to |x-y|<=R. At an unmatched coordinate,

    sum_(1<=x<=R) x^(-1+t0) <= C_(t0) R^t0.

At a matched pair use precisely its joint constraint, including the region x,y arbitrarily larger than R. If both are <=3R, their sum costs <=C R^(2 t0) by the two independent previous positive sums. If the larger, say x, exceeds 3R, then y>=x-R>=2x/3, and there are at most 2R+1 possible integer values of y. Thus the remaining portion is bounded by

    C R sum_(x>3R) x^(-2+2t0) <= C_(t0) R^(2t0).

The other order is the same. The integral comparison holds because 2t0<1. No bounds on the overall high spin ratios have been inserted, and the full infinite matched-pair tail is genuinely summed. Every matching covers its disjoint pairs and unmatched vertices exactly once, so multiplying these independent positive estimates gives

    sum_(h : D_M(h)<=R) prod_t d_t^(-1+t0)
        <= C_(t0)^24 R^(24 t0).

There are at most 2^36 graph matchings. Since D(h)<=R means at least one of these actual finite matchings attains that bound, the union upper has the same R exponent. Summing over the dyadic D shells [2^k,2^(k+1)) leaves the convergent geometric series with exponent 24 t0-nu<0. This proves (5) even after enlarging all color tuples to every independent positive integer d_t and ignoring inadmissible compact tuples which have zero amplitude.

The result is a genuine **weighted norm summability of the complete h family** together with its physical radial and ordinary-color shell histories. In particular

    sum_h [prod_t d_t] ||T_h|| < infinity.

Moreover restricting the original joint norm majorant to any actual equator dimension, ordinary exterior dimension, or radial dimension exceeding K costs at most C K^-p: if an h exceeds K the positive product of its d_t^p factors is >=K^p, and if an ordinary/radial dimension exceeds K the corresponding max shell gives 2^(p s)>= (K/2)^p. This is a simultaneous all-spin-shell moment for genuinely arbitrary incoming/outgoing geometric sectors and arbitrary radial hierarchies. It is not derived by replacing the full transfer by a selected matching block. Every one of the finitely many partial matchings was merely a cover in a positive estimate.

## 4. Consequence for the original layered four-volume operator

On the physical native order-ideal cuts already constructed in continuum-eprl-native-cube-metric-layer.md, the actual local operators act on genuine lower/upper cap color+shape Hilbert spaces, with the true spectator identities and equality/copy contractions. Their bound (5) is also an absolute operator norm expansion over the h sectors and the actual ordinary-input/output and radial shell histories, with exact finite tag contractions and complete normal integrations already performed. Even if every h label changes as the real cut evolves, the local operator terms extend by spectator identities with unchanged norm. On a region of N genuine cube updates, sum independently the positive majorants for each such local sector/shell term: discarding cross-step compatibility in this upper only enlarges it, while the real history uses the true equal-label projections. Equation (5) yields a bound C^N for the full resulting sum of contracted operator norms. Hence this *grouped by true local operators* original history series is absolutely norm summable on the whole exterior Hilbert space, not just on each given finite spin input.

The same argument bounds the omitted shell history norms where any local actual face color exceeds K by at most N C^N K^-p, via the positive joint moment at any one of the N cube moves. Every actual initial, final and internal color occurs in such a move, as proved by the real cut construction (including equator labels that persist for several moves). This controls the original transfer-normalized full box with no retained h or area projection and no restriction on the actual external shape or spin superpositions. It is consistent with, and complements, the earlier absolute **entrywise fixed-exterior** sum from the original Foss vertex bound and the separate complete compact full operator cutoff. The present statement is not a claim that one may split every exterior Hilbert color block or each uncontracted magnetic entry into scalars and still sum their individual norms; those direct sums and shape contractions are indispensable. Nor are persistent h factors inserted into the actual amplitude at every cube: the additional prod_t d_t weighting in (5) is just a stronger permitted positive majorant. The original physical face weight is still counted exactly once per face by the actual creation/destruction or radial assignment.

No matching-specific lower, unique dominant high sector, curvature saddle dominance or smooth deterministic continuum time dynamics follows from (5). The constants grow exponentially in the true number of cells, so no uniform continuum norm convergence is claimed.

## Verification boundary

AllEquatorMatchingSummability.lean verifies the exact finite dominant cap mismatch, unmatched cap inequality, split surplus and strict summation exponent choices. The graph partial matching construction, true whole mixed-map shell estimate, independent matched/unmatched positive sums and the original operator product are analytical deductions as specified above. All radial/color/tag normalizations are those of the already independently checked complete original EPRL map.