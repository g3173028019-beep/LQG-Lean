[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All conserved external puncture colors included: whole compact CP transfer, common pressure and absolutely convergent periodic sums

The recent true difference-shell and radial/correlated color-count inequalities were local in the actual equatorial spin of EACH cell. Their proofs in fact do not require those 24 spins to grow comparably. Using their exact certificates at independent physical equator logs gives a new fully unconditioned external-color result. For the same original 24-cell band, fixed triangulation, genuine EPRL vertex, ordinary face factors and original normalized cap counting basis, let

    T_all = direct_sum over ALL 24-tuples h of the actual fixed-h T_h.

Every allowed h is retained, including zero labels, arbitrarily heterogeneous ratios and unbounded independent spins. There is no projection onto a preferred h sector, or propagation changing conserved puncture colors. Then the actual T_all is compact and in Schatten p>12. Thus the actual periodic spin sewing after summing ALL formerly fixed h labels converges absolutely in its natural counting trace for every integer depth d>=13. Even with one explicit product of all boundary puncture face dimensions included as an additional weight in this sum, it converges absolutely for every integer depth d>=16. This is a result for this exact physical periodic band family and indicated summation order, not a claim about arbitrary closed EPRL foams or a face weight inserted once per time step.

Moreover the whole all-h operator is completely positive under the true countable reflected-half algebra vectorization and seam phase. Its exact single common pressure is attained among finitely many actual reflected h sectors. Any actual sequence with exterior puncture total scale tending to infinity is eventually a strictly subperipheral sector and has vanishing common-normalized unrestricted transport at every nonzero depth. This settles the unconditional principal-spectrum selection under the SINGLE common all-h normalization; it does not determine the very different per-sector normalization by each rho_h, nor the within-sector principal geometric coherence problem.

## 1. Uniform honest heterogeneous exterior bound

In each true cell t let H_t=floor(log2 d_(h_t))>=0, with d_h integer 2h+1; set

    A = sum_(24 true cells) H_t.

The local full all-tag rows of radial-cross-shell-pressure.md hold with H_t itself; their base matching and actual equator-difference row depend only on that actual local h_t. Likewise the nine paired-color-shell-tail.md Farkas certificates hold with H_t, not a shared external number. Their variables are nonnegative real log scales, all comparisons with root h depend only on the fixed actual cell h. The dyadic integer errors are uniformly bounded, and the finite fixed coefficient sets cannot acquire new constants depending on ratios of different equator labels. The true spin difference count intersects both actual endpoint h differences, whatever those two labels are; no local counting used the equality or common scale of adjacent h. Thus the earlier global comparable-growth specialization is unnecessary here.

The exact local full and three tail inequalities, written with this cell's own H_t, sum over the same actual normalized face factors and real cell incidences to

    global G-C >= (7/24) A;                                    (1a)
    global G-C >= A/8 +(1/9) M_m;                             (1b)
    global G-C >= A/8 +(1/9) M_n;
    global G-C >= (11/120) A +(4/15) M_r;                     (1c)
    global G-C >= (47/408) A +(2/51) M_max.                    (1d)

Here M_m=sum of the 36 actual nonnegative slice dimension logs m_e (not a positive part relative to a single H); M_n similarly; M_r=sum of the 14 actual radial dimension logs, and M_max is the maximum ordinary m,n,r log. To justify these factors, each actual m or n occurs in two cells, each radial in four or six, and every H_t occurs in exactly its own local inequality. These are exactly the prior physical counts. The all-log certificate even gives the sum of ordinary logs in place of M_max; the weaker maximum is sufficient.

For fixed h and all the actual ordinary dimension/difference shell bins the norm of the actual original spin/radial shell operator is bounded by C exp2(C-G) times a fixed polynomial in 1+A+M_max. All equator, radial cross and within-cap pair difference bins are bounded above by A+M_max+O(1), since each actual difference is no larger than the sum of its actual dimensions. Thus the number of choices of these ordinary/comparison shell bins at fixed M_max has a polynomial bound in 1+A+M_max, with fixed degree and constants. This statement counts only shell indices, while the actual possibly very large integer-spin multiplicities were already accounted by the genuine row/column Schur inequalities. The bound is valid for any fixed h, uniformly in its arbitrary dimensions. No additional sum over actual h values has yet been performed.

Blend (1a) with (1d), assigning any small fixed positive weight to the latter; taking that weight sufficiently small for any given epsilon>0, then sum M_max with its genuine geometric margin. We obtain

    ||T_h|| <= C_epsilon 2^(-(7/24-epsilon) A) (1+A)^B.       (2)

This is new uniform arbitrary external heterogeneity control, not a conclusion by replacing all 24 h by their maximum (which would pay spurious scale constants). In particular if even ONE actual equatorial spin diverges, then A tends to infinity and this true sector norm vanishes. For the earlier comparable-h family A=24 log2 J+O(1), (2) recovers J^-7+epsilon after rescaling epsilon. No lower specific to a nonmatched arbitrary h is needed to prove the absolute result.

## 2. Complete all-h compactness, singular tail and actual periodic trace

The fixed-h cap space uses the real orthonormal spin/color/tag counting normalization, with 24 tetra tag ranks at most their actual equator dimensions. Use the full h direct sum of those spaces. For a chosen integer budget L let P_L project onto ALL physical cap states satisfying

    2 A + M_m <= L.

This is a finite-rank approximation INCLUDING actual external h and the ordinary cap spins and tags, not a separate truncation on each h with unbounded total rank. For a fixed dyadic tuple of the 24 actual h and 36 actual slice spins, the number of their integer label choices is at most C 2^(A+M_m), by the genuine respective dimension bins. At any such labels the full compact invariant tensor multiplicity is at most prod_t d_(h_t) <= C 2^A. Hence the whole orthonormal state count for that tuple is at most C 2^(2A+M_m). The number of possible such dyadic tuples under the budget is polynomial in 1+L (there are only 60 logs). Consequently

    rank P_L <= C (1+L)^B 2^L.                               (3)

For any fixed h, removing this real cap projection omits exactly the shells with at least one of 2A+M_m or 2A+M_n exceeding L. The physical local margins (1a),(1b) give the sharper combined genuine uniform margin

    G-C >= (1/4)*(7A/24)+(3/4)*(A/8+M_m/9)
          = (2A+M_m)/12,

and the same with M_n. Thus every omitted shell has G-C>=L/12. Combine this with the other actual bound (1d), which has G-C>=c(A+M_max), for some absolute c>0 (e.g. 2/51). After fixing A, the shell norm sum in the omitted sector is bounded by a sum over M_max of polynomial(A+M_max) times

    2^(-max(L/12,c(A+M_max))).

Taking the supremum over all fixed h is bounded by the sum of that same envelope over nonnegative A and M_max; this is only a sum over the possible budget integers to upper-bound a supremum, not an extra integer-spin count (the actual h-state count is instead used in (3)). Splitting this envelope at A+M_max = O(L) leaves a geometric tail; it gives

    || T_all-P_L T_all P_L || <= C(1+L)^B 2^(-L/12).          (4)

The direct sum is bounded by (2), all h-sector sums being the original operators, and its finite-rank approximation (4) proves compactness of the whole countable external-color space. For a simultaneous physical radial cutoff R retain only those actual radial terms with M_r<=R. Its omitted shells obey (1c), hence gain at least 4R/15 as well as (1d), and the same envelope summation gives the independent uniform error C(1+R)^B 2^(-4R/15). All finite cap/radial cutoffs are the actual spin-regulated operators (with noncompact group integrations complete), and the cap approximation bound remains uniform if arbitrary such radial terms are removed. This explicitly justifies a common sequence of cutoffs exhausting all exterior AND internal labels.

The true singular-value min-max theorem for the finite rank (3),(4) now gives

    s_n(T_all) <= C n^(-1/12) (1+log(2+n))^B1.                (5)

In particular the single whole all-h direct sum is S_p for EVERY p>12, as are the regulator operators uniformly in singular tails. Norm convergence together with this uniform tail for differences implies S_p convergence as in the earlier fixed-h proof; no extra cap spin count or h multiplicity is taken after that. For integer d>=13 the actual periodic spin-sewing traces of the finite all-label regulaters hence converge to the full common trace Tr(T_all^d) by Schatten Holder/telescoping. Its direct-sum identity and absolute convergence are

    Tr(T_all^d) = sum_h Tr(T_h^d),
    sum_h |Tr(T_h^d)| <= sum_h Tr|T_h|^d
                       = Tr|T_all|^d < infinity.              (6)

The argument includes ALL formerly fixed h labels, not just a finite area packet family or every h separately with uncontrolled constants. The physical T_h normalization is the existing one for a band with those h conserved, including its radial face factors and slice half-face factors; (6) is their ordinary external counting trace. It does NOT turn this external-h sum into a claim of absolute convergence for arbitrary closed triangulations or for early absolute expansion over every signed internal side tag. Our proof keeps the same true finite signed side identities as in the local integrated bound.

## 3. Explicit once-weighted external face sum (if desired)

If the sum over the formerly fixed puncture labels carries one additional explicit ordinary face-dimension product

    W(h)=prod_(24 puncture faces) d_(h_t),

the analogous result is also rigorous. This is a separate meaning of an external-color-weighted periodic sum; nothing is multiplied into each transfer layer. Represent this specific integer weighting mathematically by the direct sum T_weighted of W(h) disjoint copies of the original T_h. It changes only trace multiplicity, not one-layer dynamics or its norm. Since W(h)<=C 2^A, impose the rank budget 3A+M_m<=L on this sum. Rank now remains <=C(1+L)^B 2^L, counting h labels, actual invariant ranks, and this extra explicitly chosen multiplicity precisely once. The appropriate combined gain from (1a),(1b) is

    (5/12)*(7A/24)+(7/12)*(A/8+M_m/9)
         = (7/108) (3A+M_m).

The same max-envelope argument with (1d) gives global cap tail O(poly(L)2^-7L/108), with exactly the same independent radial tail. Hence

    s_n(T_weighted) <= C n^(-7/108) (1+log(2+n))^B,
    T_weighted in S_p for every p>108/7.

At each integer d>=16, since 16>108/7, the actual once-weighted cyclic sum is absolutely convergent:

    sum_h W(h) |Tr(T_h^d)| <= Tr |T_weighted|^d < infinity.

This is not a degenerate regularization by continuously chosen weights or an insertion of W(h) every step. It covers precisely a counting or once face-weighted external label sum of the specified true periodic band family. The analytic argument does not assert that some arbitrary topology's closed-foam face incidence requires that weighting; when the ordinary model prescribes precisely it, that sum is covered. Other weighting and other topologies are not claimed.

## 4. Real full countable reflected-half algebra: actual common positive pressure is attained at finitely many h sectors

The previous finite half-area Gram theorem was on a finite selected geometry ensemble; its HALF identification and pointwise orientation proof are algebraic and apply to arbitrary actual label lists. Here the countable union need no extra geometric reconstruction. Index i by all possible twelve external equator labels on the R disk; let H_(i,s) be its actual complete half-cap space for genuine common seam colors s, possibly zero if inadmissible. An arbitrary full h is uniquely a pair i,j, with the S labels transported by the actual pointwise reflection. The genuine full cap space for this sector is direct_sum_s S_2(H_(j,s),H_(i,s)). The whole external-color direct sum is therefore unitarily

    direct_sum_s S_2( direct_sum_i H_(i,s) ).

The seam phase F(s)=epsilon_(s_(4,7)) epsilon_(s_(8,11)) of the actual prior orientation proof is independent of i,j because it follows from the real shared Gauss parity of the common cut. The true actual half operator A_i(t,s,xi) at any shared datum includes every original coherently summed interior radial and tag history and actual group integration. With both halves present, the original T_(ij) after F rephase equals the actual mixed block map sum_(s,xi) A_i X A_j† for all pairs. This depends only on the original ordinary pointwise mirror sewing and its unchanged orientations, not on the existence of some common classical geometry realizing every arbitrary quantum color list. Inadmissible sectors contribute zero.

For every FINITE set of half labels I, this exact map on the direct sum of corresponding rectangular HS corners is CP by the already proven actual finite mixed half Kraus argument. It includes every fixed-h complete block for i,j in I; we are not projecting into a finite radial or tag space. The actual T_all is already bounded and compact by sections 1,2. For any positive operator X in its true countable HS algebra (and for any fixed finite matrix amplification), compress its underlying half spaces to a finite set I of label indices. Since each block T_(ij) preserves the actual external h, the compression of the OUTPUT from the complete map to those corners is exactly the finite-label CP map applied to the compressed INPUT. The resulting positive finite block corners exhaust the true Hilbert-Schmidt operator in norm: the label-sum projections converge strongly to identity on the underlying Hilbert space, and finite-rank approximation of an HS operator gives that property in HS norm. Positivity is closed in the Hilbert-Schmidt norm, also after any finite amplification. Therefore the actual all-h phase-rephased full transfer is CP on the complete COUNTABLE reflected half algebra. This is not an imposed probabilistic evolution across changing h: the external h are still conserved blocks exactly.

For every finite pair (i,j) the actual mixed pressure inequality gives

    ||T_(ij)|| <= sqrt(rho_(ii) rho_(jj)),   rho_(ii)=||T_(ii)||.

All these genuine reflected diagonal maps are compact CP and have positive principal ends equal to their norms. Thus the COMMON whole pressure is

    rho_* = ||T_all|| = sup_i rho_(ii) >0.

The positive nonzero lower comes at least from the actual h=0 reflected vacuum transfer (already proved). By (2) the norm of the reflected completion i,i tends uniformly to zero as its total exterior spin log tends to infinity. For any fixed positive lower r0 from the true vacuum, only finitely many i can have rho_(ii)>=r0/2: the nonnegative logs bounded in sum give finitely many integer spin labels. Hence rho_* is actually a MAXIMUM, attained at at least one genuine fixed reflected half label list i_*. Its positive eigenvalue is a genuine positive global principal end, not just the absolute norm of a cross operator. There is no numerical claim of the maximizing label list, vacuum dominance, or uniqueness. The entire modulus-one sector of T_all/rho_* can occur only between i,j with rho_(ii)=rho_(jj)=rho_*, by the actual mixed norm inequality. There are finitely many such half labels, and compactness gives finite total principal dimension. As in the finite peripheral algebra construction, cross top coherence of those bounded sectors may still depend on actual complete half Kraus data; it is not assumed.

The once-weighted trace representation in section 3 even has a matching algebraic amplification if useful: W(h_ij)=W_i W_j where W_i=prod_(12 R punctures) d_h is a finite integer. Replace H_(i,s) by H_(i,s) tensor C^(W_i), and actual A_i by A_i tensor identity on its new multiplicity factor. The genuine full HS block between i,j repeats T_(ij) exactly W_i W_j times, giving the once-weighted direct sum of section 3 with unchanged pressure and CP property by the same finite label exhaustion. Thus its odd periodic traces, when trace class, are nonnegative by the previous finite CP matrix-corner argument, as are the odd unweighted global traces. No physically new puncture representation or multi-layer weight has been inferred from this convenient proof of absolute sum.

## 5. A true unconditional large-h spectral selection under one COMMON all-color norm

Use the actual single positive pressure rho_* of the whole T_all, and its true unmeasured common-normalized S_all=T_all/rho_*. This norm exists without choosing a finite color packet or a separate h-dependent factor. For ANY genuine fixed-h subspace with A unbounded along a sequence, the exact invariant-block power and (2) imply for every integer k>=1

    || S_all^k restricted to H_h || <=
      [ C_epsilon 2^(-(7/24-epsilon) A) poly(1+A) / rho_* ]^k.

For sufficiently large A this base is strictly less than one and tends to zero uniformly over every physical cap shape and spin in that sector. For the true comparable macro family it is O(J^-7+epsilon polylog J)/rho_* before the kth power. This is a genuine unconditional complete suppression at every unmeasured positive depth of large puncture sectors under the single ALL-h common scalar pressure; no weak fixed-h Rayleigh lower or unresolved near-top off-diagonal occupation is needed. At a fixed q>0 only finitely many h sectors can possess any eigenvalue of absolute size >=q rho_*. In particular the ALL-h positive principal sector cannot occupy the asymptotically growing macroscopic h. There is no projection onto a preferred geometric label subset at intermediate layers; the sectors are actual conserved external h of the original model.

This is explicitly a statement about that one global common normalization. The per-sector pressure rho_h may itself decay, and renormalizing each h by its OWN rho_h gives a different normalization law. The earlier fixed-h geometric asymptotic, positive spectral self weight, and unresolved fixed-h principal occupation continue to have their own distinct meanings. Nor does common all-h suppression imply a uniform proper-time limit for a separately rescaled actual refinement family. The new result is one precise spectral selection law for the truly externally unconditioned original band, with no ad hoc vacuum projection or asserted universal continuum refutation.

## 6. Verification

AllPuncturePressure.lean checks the exact scalar convex budget identities matching the physical state counts and the once-weighted trace depth thresholds. The only required local inequality certificates are the already exact radial-cross-shell and paired-color-shell rows, which are simply evaluated at each actual local H_t (no new floating search or test needed). The complete norm/coercive shell sum, all-h rank accounting, Schatten limit, exact reflected half vectorization/CP countable extension and pressure selection are explicit analytical deductions from the established physical map. Fixed-spin group integrations and actual standard face factors remain unchanged throughout. No all-label numerical computation, no additional geometry construction or literature correction is used.
