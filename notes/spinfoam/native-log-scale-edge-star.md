[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A logarithmic bulk edge-star surplus for the complete original native EPRL amplitude at arbitrary equator hierarchies

The actual mixed-scale primal edge-star obstruction in MixedScaleEdgeStarPressure can be applied simultaneously at every separated dyadic scale. This removes its two-scale high/microscopic equator assumption. We obtain a true quantitative geometric pressure loss for ANY prescribed mutually consistent actual h profile on a full native four-volume, even when the high labels are sparse, hierarchical, or separated only at some of the scales. The argument retains all its original ordinary and radial histories and compact tags and uses the actual positive whole-shell operator norm majorant rather than a chosen saddle or a matching approximation.

## 1. Actual separated scale flags without assumed high or matched h

For a physical dimension d=2j+1 let ell=floor(log2 d)>=0. On a genuine native cube c write Q_c for the summed strict local surplus in these integer dyadic logs,

    Q_c = sum_(14 radials x) deg(x) ell_r(x)
             + sum_(24 flags, both caps) q_t,
    q_t = sum_(three lateral logs) ell - ell_(h_t).

The exact compact cap polygon in dimensions gives B_t>=d_h/3 for its largest lateral B_t. Therefore ell_B>=ell_h-2 and, if M_t is its second-largest lateral,

    q_t >= ell_M(t)-2.
    Q_c+96 >= sum_x deg(x) ell_r(x) + sum_(48 caps) ell_M(t).   (1)

All these inequalities concern actual allowed color tuples in the Hilbert maps. The exact prior mixed-side strict coefficient, originally stated with real logarithmic bounded rounding slack, gives after conversion to dyadic floors the same shell inequality with only a constant per cube:
sum(G-C) >= 2 sum_t log2 d_(h_t) + Q_c/96 - C. The actual radial weights/counts and external weights are already present there.

For integer scale k>=1 call a physical face active if ell>=k. An individual actual flag (NOT the entire cube) is bad at scale k if at least one of the following holds:

* some one of its ten physical triangle dimensions has |ell-k|<=2 (an exceptional scale near a real label);
* any of its three actual radial labels is active;
* either of its two true cap second-largest lateral dimensions is active.

Otherwise call that flag good at k. These are scale diagnostics of the real physical color histories, not a proposed measurement, selected matching or modified tensor. At a nonexceptional scale every face is either large with d>=2^(k+3) or small with d<2^(k-2). Hence any actual four-leg compact invariant cannot have exactly one active face: even the weakened dimension polygon would be violated (largest >=8*2^k, sum of other three <3*2^k/4). For a good flag every cap has at most one active lateral and every radial is inactive. The true cap Gauss polygon therefore forces its h active if and only if precisely one of its lateral sides is active. Because h is genuinely common to that flag's source and target, both have one active side or neither. At an actual side with source lateral active and target lateral inactive the two physical radials are inactive as well, making a sole active side face and violating its actual compact polygon. Thus if h is active, source and target have the SAME active ordinary side. If h is inactive, all its other faces are inactive.

Consequently every good flag has either zero active triangular faces, or exactly three active faces h,m,n around one middle primal edge. This is the exact physical statement in MixedScaleEdgeStarPressure, now obtained at each integer threshold with neither a two-scale window nor any high h assumptions. The three active triangles are the three true triangles containing e=A intersect B intersect C, where A,B are the actual lower/upper cap tetra and C the selected physical side tetra. The edge e joins two of the three middle vertices of its native chain. Any actual adjacent tetra containing e has precisely two active faces whose intersection is e; a neighboring good simplex must be active with the same primal edge. Every shared label is genuinely a physical same-face label.

## 2. Bounded count of bad scales and the whole bulk witness inequality

Take any actual active h incidence in a completely interior cube at scale k. If its flag itself is bad at k it already has a witness. Otherwise its genuine chosen edge is one of the three middle rank pairs. At least one endpoint has rank1 or rank3. If it starts at rank1, the actual upper facet tetra omitting v0 contains e and its two active triangular faces. Crossing that facet toward the first permutation direction's native successor (first axis moves to last) makes this edge's first endpoint the new local primitive corner 0. If the edge ends at rank3, cross the actual lower facet tetra toward its last direction's predecessor; the endpoint becomes the new local primitive corner 4. Such a neighbor exists by complete interiority. Its high status is the same at this threshold, since it is the same two actual triangular colors regardless of its potential different h pattern. If that specific neighboring flag were good at k, its active simplex would therefore have the same edge e, impossible because its e is no longer middle. That actual adjacent flag must be bad at k, independently of the other flags of its cube. These are exactly the independently replayed 72 actual flag/middle-edge cross-facet cases from MixedScaleEdgeStarPressure, with no change in the native triangulation.

Let F_bulk(k) be the number of active actual h flag incidences in completely interior cubes, and B(k) the number of all actual FLAGS bad at this k. Each bad flag can witness at most its own h incidence and one adjacent flag on either of its two actual cap tetrahedra. Indeed the forward witness always crosses the other flag's lower cap tetrahedron, whose adjacent native predecessor simplex is unique, and the backward witness always crosses its upper cap tetrahedron, whose adjacent successor simplex is unique. No bad flag can simultaneously witness arbitrary other flags in a neighboring cube. Consequently the actual incidence count gives the stronger inequality

    F_bulk(k) <= 3 B(k).                                  (2)

This is a finite geometric counting statement for ANY compatible original physical color history. It neither treats the witness events as statistically independent nor assumes all h are high. High labels counted on two cube h occurrences are precisely two actual incidences, as required by the corresponding two local pressure scales.

Now sum over k>=1. A flag has at most 5*10=50 exceptional scales, because each actual integer ell can be within two of at most five positive integer thresholds. The thresholds with some radial active are at most the sum of its three actual radial logs, and those with a second-largest cap lateral active at most the sum of its two actual second-largest logs. In this flag write Q_flag for its three radial logs plus its two cap q's. The actual cap polygon floors bound the combined radial/second-largest log sum by Q_flag+4 (each q>=ell_M-2). Hence

    number of scales bad at one flag <= Q_flag+54.

The right side is nonnegative even for minimal cap logs. Summing over all 24 flags of a cube gives Q_c+54*24=Q_c+1296, with exactly the actual radial incidences already in Q_c. Combining with (2) proves the genuine global physical surplus inequality

    sum_c Q_c >= (1/3) sum_(completely interior c,t) ell_(h_ct)
                                         -1296 N.          (3)

Indeed sum_k F_bulk(k) equals the sum of the actual interior equator log floors. This is a new cross-cube coercivity term, not a local ansatz requiring one common J or macro fraction. In contrast to the preceding two-scale good/bad theorem it penalizes a physical hierarchy at every separated threshold, including many intermediate high scales and arbitrarily slowly escaping equator labels. No assertion about probability of a history is needed.

## 3. Entire original fixed h-profile norm with arbitrary interior ordinary/radial shapes and scales

Specify any one physically consistent h-color profile on the native full four-volume: each actual triangle that is a conserved equator anywhere has one actual label, with all its other appearances constrained to that same label. The values may vary arbitrarily between locations and vastly different scales; no equality, matching or comparability is assumed. If some such profiles are inadmissible their sector operator is zero. Denote by U_h this actual integrated profile contribution to the whole original amplitude, with every other ordinary and radial spin, every compact tag and every original Lorentz normal freely summed. We regard this fixed profile as a color-sector contribution, not a prescription to measure conserved spins as the full dynamics evolves.

Use the weighted all-equator complete original norm summation and the native true cut composition. At fixed cube h and its true ordinary/radial dyadic shell B, the previously proved actual operator bound (positive sum of its fixed-radial-history norms after the real Hilbert color/tag maps) is of the form

    b_(h,B) <= C_delta [prod_flags d_h^-2]
                      2^(delta max(ell_H,s)) (1+ell_H+s)^b
                      2^(-Q_c/96),

where H=max d_h in that cube, ell_H=log H, and s=max actual ordinary/radial log. Floors and harmless bounded branch rounding cost only a fixed constant as above. This is the true local G-C bound including actual radial weights/count and all ordinary color Hilbert direct sums. Also each local Q_c>= (s-ell_H)_+-C by the previous general all-h proof: a large radial directly contributes, and an escaping lateral at a cap contributes its excess above its local h; the other cap surpluses have fixed lower bounds. No high comparability assumption enters.

In the actual global history grouping, each physical shared color must match its true occurrences on the cut. Inconsistent local shell lists have zero composed operator. On any compatible list the actual dyadic high/low statuses are shared, so (3) holds for that list: its scale diagnostic is expressed on the actual dimension logs, which are constant on the dyadic bins used in those lists. If the finer h labels are fixed here they supply their exact floors; otherwise consistency is the same. Restrictions of the original mixed operator maps to actual compatible source/output boxes are orthogonal projections, not independent ordinary label sums. Thus we may extract the new cross-cube gain before doing the remaining positive local shell sums.

Split the product of the strict phase-loss factors into two equal portions,

    2^(-sum_c Q_c/96)
       = 2^(-sum_c Q_c/192) * prod_c 2^(-Q_c/192).

By (3) the first factor is bounded by

    C^N prod_(completely interior c,t) d_(h_ct)^(-mu),
    mu=1/(192*3)=1/576,

with the harmless conversion from log floors absorbed in C^N (at most 24N h incidences). The remaining local factor and the independent all-h escape inequality give an absolutely convergent local shell sum after choosing the freely small delta relative to 1/192. Indeed for s<=ell_H the number of dyadic tuples and the norm logarithms are polynomial in 1+ell_H, times H^delta; for s>ell_H the remaining factor 2^(-(s-ell_H)/192) makes the sum geometric when multiplied by the arbitrarily small normal power. Thus for each actual local h tuple the sum of the remaining normalized positive shell majorants is at most C_eps H^eps for every chosen small eps>0. All fourteen true radial dimensions remain independently summed with their actual weights/count already included, and every true side identity and complete input/output shape array is retained. The physical composition norm uses only genuine spectator identities and copy/equality contractions of norm <=1.

After extracting the global geometric factor we may enlarge the remaining positive sum to all independent LOCAL dyadic-shell lists (without the original cross-cube compatibility) to obtain a valid upper; we do not make their actual physical colors independent in the contraction itself. The convergent grouped history norm sum from AllEquatorMatchingSummability legitimizes restriction to the fixed h profile and the exact product grouping. Consequently

    || U_h || <= C_eps^N
          [prod_(all cube flag incidences c,t) d_(h_ct)^(-2)]
          [prod_(completely interior c,t) d_(h_ct)^(-mu)]
          prod_c H_c^eps.                                 (4)

This is a real extra bulk loss beyond the product of local high-area pressure scalings for arbitrary equator hierarchies, without requiring an a priori pattern of high vs microscopic h. The same physical spin may enter more than one local h incidence; powers in (4) are per actual incidence, exactly as the local normalization cost already is. There is no independent additional sum over those repeated labels. The result concerns the normalized original operator of the fixed global h-color profile rather than merely a bound on some selected vertex stationary contribution.

Since H_c^eps<=prod_t d_(h_ct)^eps, choosing eps<mu/2 retains at least half the geometric suppression on EVERY interior h incidence, with only an arbitrarily small power loss on the true boundary-collar h incidences. For completely comparable high h=Theta(J) this is a small but genuine extra power per interior cube, consistent with the stronger specialized macro-equator theorem. More importantly, at an arbitrary heterogeneous high profile, the extra penalty multiplies its actual high labels wherever they occur in the true primitive interior. In the truly low-color interior sector no large penalty is forced by (4), and its possible complete amplitude is a different problem (the large-real-gamma low-spin phase gives one actual controlled regime).

The count uses a conservative per-flag threshold exception budget and the actual one-per-cap-tetrahedron witness multiplicity, not optimized exponents. No exact whole-volume spectral coefficient or dominance of an unrestricted signed complementary profile follows from (4) at general gamma: to obtain such a comparison one needs the actual full amplitude normalization, not merely the product of local pressure area factors. Nor does (4) compute the phase of any individual nonflat saddle. Its content is a genuine universal bulk geometric surplus of the original all-h shell series and the resulting fixed-profile operator pressure penalty, independent of any imposed matching dynamics or metric closure constraint.

## 4. The same scale argument controls ALL actual interior simplex face incidences, including low-h radial/ordinary escape

The preceding witness can count more than active h incidences. Let I_bulk(k) count every active one of the ten physical triangular face incidences of each actual 4-simplex (flag) in a completely interior cube at threshold k. A bad flag contributes at most ten such incidences. A good flag either contributes zero or has the precisely three active faces about its middle edge. Each good active flag has the immediate adjacent bad-FLAG witness proved in section 2. For these good flags a bad flag can witness at most the two neighboring flags across its actual lower/upper cap tetrahedra; there is no self witness in this part. Hence the good active flags contribute at most 3*2 B(k), and in total

    I_bulk(k) <= (10+6) B(k)=16 B(k).

Summing integer scales with the same per-flag exceptional count and original Q gives the further independent whole-history coercivity

    sum_c Q_c >= (1/16) sum_(interior physical simplex face incidences f)
                           floor log2 d_f -1296 N.        (5)

This is not limited to high h: it includes all actual interior ordinary and body-diagonal radial incidences even if the entire h array is microscopic. Repeated faces are counted according to their TRUE local simplex incidences, just as Q_c sums its actual flag costs; no new independent spin dimensions are thereby introduced. In particular a large actual radial color cannot avoid inclusion because its h is small.

For a prescribed consistent global h profile, split the original strict global surplus in half as in section 3, now using (5). The product of positive local shell operator majorants is bounded by its usual denominator/normal factors and a genuine extra product over completely interior 4-simplex face incidences,

    prod d_f^(-1/3072),       3072=2*96*16.

The half of the strict surplus left over again supports the independent local all-ordinary/radial shell summation, with the same freely small loss and fixed h normalization as before. Thus the stronger weighted version of that genuine grouped operator bound is finite:

    sum_(compatible actual local shell lists)
          [prod_(interior simplex face incidences f) d_f^(1/3072)]
          [product of their actual contracted operator-norm majorants]
       <= C_eps^N [prod_(all cube flag incidences c,t) d_(h_ct)^-2]
                    prod_c H_c^eps.                       (6)

In this displayed positive grouped-shell majorant the written d_f powers may be taken as the upper endpoints of their actual dyadic bins (within a fixed factor of every true value); their accumulated floor slack is at most a fixed further constant per cube. This is exactly why the bound applies to genuine shell histories without extracting each ordinary/magnetic label as a separate norm sum. It does not assert convergence of an arbitrary scalar regrouping of uncontracted tensor entries. Compatibility is the true same-label restriction, and after extracting the geometric factor it is only the positive UPPER that is enlarged to independent local shell lists. In particular any actual sector specified by whole high face bins has the corresponding relative loss K^-1/3072 per marked interior face incidence with dimension >=K, and actual narrower windows follow by orthogonal color restrictions or genuine selected radial-history majorants. The h-only bound (4) remains sharper for equator labels specifically and is independent of this all-face version.

These all-face tails identify a bulk geometric penalty even for possible low-equator yet large ordinary/radial nonmetric configurations. They compare the actual group-integrated sectors to their physical product of local h pressure area factors, with every other actual history retained; they are not a comparison to the unknown unrestricted physical normalization at conventional gamma, nor a positive probability distribution over interior histories.

Verification: NativeLogScaleEdgeStar.lean records the elementary separated polygon impossibility, rank-edge alternative and exact exception/witness/exponent budgets; the actual 72 native cross-facet edge cases were independently replayed in MixedScaleEdgeStarPressure and are reused with the threshold diagnostic, not re-enumerated. All original all-color norm bounds, actual global label consistency, bulk geometric count and positive shell majorant composition are the analytic deductions above.