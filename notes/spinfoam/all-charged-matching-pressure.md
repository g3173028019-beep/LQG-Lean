[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete mismatch-extended charged pressures for all comparable high equator arrays, and the exact two-cell leading operator with stable seam charges

This extends all-perfect-matching-pressure.md beyond exact h equalities and macroscopic gaps. It uses the newly established truly uniform finite-power matching comparison and the strict whole mixed-side bound. No growth-rate assumption on the mismatches remains. In particular one no longer loses control when a nominal or alternative matching has a mismatch which tends to infinity more slowly than every fixed power of J.

## 1. Fixed mismatch labels and their actual charged cap spaces

Use any of the 169 genuine perfect matchings M of the native flags. Give each selected edge e=tt' a fixed canonical ordering of its two incident flags, and let

    a_e=h_t, delta_e=h_t'-h_t.

Here a and delta are actual spin units; delta is a signed half-integer. They need not be equal in the finite model. Write b_e for the physical shared matching color on one cap, sigma_e=b_e-a_e. At t the genuine high cap pair is (a_e,b_e), of local offset sigma_e; at t' it is (a_e+delta_e,b_e), of local offset sigma_e-delta_e. The analogous statement holds independently at the target. No new intermediate spin register is introduced. The stable limiting cap space for (M,delta) retains every non-M ordinary color and compatible shared offset sigma, and at the two incident tetrahedra the actual low-pair rank interval starts at the corresponding |sigma| or |sigma-delta|. True half-integer parity constraints depend on these charges and the ordinary spins, not on the growing common reference a_e since 2a_e is an integer. All chosen-side shared tags retain the two actual high boundary labels b_e,b'_e; their difference is sigma-sigma' independently of which incident reference was used. The stable tag basis on that side is the same at both incidences.

Let P_(M,L) keep only the non-M ordinary dimensions <=L. The exact compact polygons at the two caps of each selected edge force

    |sigma_e|<=2L,   |sigma_e-delta_e|<=2L,
    |delta_e|<=4L.                                      (1)

These are conservative spin-unit inequalities. Consequently a finite low cap is empty if one |delta_e|>4L. This is true on the original physical array and on its stable charged coefficient space. Write ||delta||=max_e |delta_e|. We make no assumption that every fixed delta has nonzero cofinal amplitude or even that a particular fixed finite low cap has an admissible state.

## 2. True finite-power norm comparison uniform in all freely varying mismatch arrays

Assume only that all actual d_(h_t) are in [cJ,CJ] with fixed positive c,C. For any M and genuine nonempty comparison sector P_(M,L), at each flag use its own actual h_t as the high triangle reference. Its two other high edges are b_e,b'_e, each within O(L) of that h_t by the true polygon. Thus the local high residual polynomial, north coefficient attenuation, common high overlap exponent and actual two-Fourier integral in PowerWindowFiniteMatchingComparison are exactly those of the charged calculation with local charges sigma or sigma-delta. Every fixed-order coefficient bound is uniform over these actual labels, since their absolute local charge and low pair rank are bounded by O(L); no assumption of a small global mismatch independent of L is required. Both endpoints of the selected side use their own true cap charge but the SAME shared side-tag carrier by the preceding identity. Their local noncompact normal gauges and local chosen C roles are those of the all-perfect-matching proof.

The restored radial and normal estimates already extended to every M, and they do not require h_t=h_t'. In particular the actual unmatched primal graph is connected by the same bypass proof; its real side polygons give exactly the same radial difference band O(L) and the same C L^409 K_rad^-45 integrated radial tail. The actual four low crossing links and positive normal cut graph are unchanged, giving the same C L^424 exp(-cT) omission. The finite external coordinate count again has an O(L) shared offset range per edge and O(L) genuine rank range at every tetrahedron, no independent extra count of delta, which is fixed by the actual exterior h tuple.

The actual normalization now uses

    Z_h = prod_t d_(h_t)^2,

even if the two selected endpoint references differ. The product of the two normalized high triangle factors on e leaves, with its physical exterior half-face weights, precisely the ratio

    sqrt(d_(b_e) d_(b'_e)) / sqrt(d_(h_t)d_(h_t')).

It tends to one uniformly with error O(L/J) on the actual true comparison space, directly by the two polygons. This is the only change from the exact matching normalization factor, and is of lower order in the original compact comparison. The actual magnetic orientation products continue to cancel the common reference parity across m_e,n_e; local true offset phases and actual identified charge carriers are kept. Fixed parity conventions of half-spins can be included in the stable coefficient bases, as in the original charged comparison. In particular no high ratio or a reference difference between distinct triangles appears in an uncontrolled exponential.

It follows that each fixed (M,delta) has consistent full finite charged limiting matrices A_(M,delta,L). More strongly the same true finite-power comparison (all original radial histories, tags and Lorentz normals restored) holds uniformly for every actual comparable h array and all M:

    || Z_h P_(M,L) T_h P_(M,L) - A_(M,delta(h),L) ||
                    <= C [J^(-41lambda)+J^(-lambda)+J^(-c1)]   (2)

on L=floor(J^lambda) for a sufficiently small fixed positive lambda. If there is no actual low sector, the corresponding stable finite matrices are also zero by the same coupling conditions, and the statement is trivial. The comparison uses the true stable coefficient embedding at each cap and at its common side tags. Equation (2) is not based on fitting a varying-charge limit or assuming boundedness of the cofinal matrices.

## 3. Uniform compactness and mismatch decay, including arbitrary slow escape

The finite-J annular bound (2) of all-perfect-matching-pressure.md used only the true low ordinary sector and strict global surplus. It therefore holds on P_(M,2K) and P_(M,K) for arbitrary comparable h, independent of their delta. Indeed each actual non-M dimension there is small compared to J, the selected side is the true dominant, and an omitted ordinary color >K forces the real second-largest lateral to exceed K. All remaining radial or ordinary high hierarchies are handled by the same all-h surplus escape. Uniformly,

    || Z_h(P_(M,2K) T_h P_(M,2K)-P_(M,K)T_h P_(M,K)) ||
                           <= C_eps J^eps K^-nu1.         (3)

For a prescribed delta and K, if A_(M,delta,2K) is nonzero, (1) implies ||delta||<=8K. Choose the legitimate comparison references a_e=J_K=ceil((2K+1)^(1/lambda)) on the fixed oriented matching, and h_t'=J_K+delta_e. They are all positive comparable to J_K for large K, allowing integer or half-integer as required. Every physical h flag belongs to exactly one selected edge, so this choice is consistent on the entire array without imposing an independent contradictory equality elsewhere. The true window comparison (2) and (3) can be used at this J_K, with actual delta. If the finite matrix is empty, no estimates are needed. Choosing eps<nu1 lambda/2 as before proves an annular cofinal estimate

    || A_(M,delta,2K)-A_(M,delta,K)|| <= C K^-beta         (4)

with a single positive beta and constant independent of every actual M and delta. There is no J^eps limit at fixed K; this is the same legitimate polynomial-J comparison bootstrap, now chosen uniformly over all deltas with nonempty finite windows. This is the crucial additional step.

Summing dyadic (4) gives the complete compact self-adjoint T_inf^(M,delta) on ALL its stable charged colors and shapes, with uniform finite-window tail C K^-beta. Its norm p_(M,delta) is uniformly bounded because for a fixed small K there are only finitely many delta with nonempty A_(M,delta,K), and each of those finite matrices is bounded. Moreover by (1) we may take K comparable to ||delta||/8 when delta is large, so A_(M,delta,K) is empty. Thus

    p_(M,delta) <= C (1+||delta||)^(-beta).                (5)

This is an operator result with the complete actual cofinal charges and low colors, not a component of an artificially matched sector. It gives strict suppression even for arbitrarily slowly escaping mismatches. For delta=0 it reproduces the actual positive norm lower of all-perfect-matching-pressure; for other fixed delta it makes no assertion of a general positive lower.

## 4. Full comparable-h pressure formula without any fixed equality graph

Again use the true cap projection P_K keeping the second-largest lateral <=K at every flag, K=J^lambda sufficiently small compared to J. Each retained cap defines an actual perfect matching by its unique large dominant at both incident flags. Without any h separation assumption, the complete P_K is exactly the orthogonal sum of the P_(M,K) over ALL 169 genuine perfect matchings, some empty. Every actual cap outside P_K has log K strict surplus; the previous true complete shell estimate makes its normalized omitted norm O(J^-eta). Between different matching sectors the real shared side polygon forces a giant radial, so their cross norms are O(J^-eta') as before. Neither argument relied on the two equator labels being exactly equal. Therefore as a genuine whole operator, after identifications of the corresponding stable charged spaces at this J,

    Z_h T_h = direct sum_(M) T_inf^(M,delta_M(h)) + O(J^-eta0) (6)

in norm, for eta0>0 uniform on [cJ,CJ], after possibly decreasing it to absorb logs. To verify the remaining step in (6), compare each actual low sector using (2), and replace its finite charged matrix by the full compact one with the uniformly controlled tail (4). If the physical low sector is empty because its mismatch exceeds the window, that compact operator is itself small by (5), or directly by the zero finite compression and (4). There are only finitely many sectors, so sums of errors preserve the uniform positive power. The varying stable cofinal Hilbert spaces may be embedded orthogonally at each J, and the omitted actual high-sector complement is zero on the comparison side; the norm statement uses these legitimate isometric comparisons. It does not mean the delta vectors are being held fixed while actually varying in the finite amplitude.

Consequently the entire true spectrum in norm and the whole pressure obey

    | Z_h ||T_h|| - max_M p_(M,delta_M(h)) | <= C J^-eta0.   (7)

This is the full arbitrary comparable-color pressure classification in terms of its genuine compact charged mismatched sectors, rather than an upper selecting one preferred M. The macro ratios enter solely through Z_h and the actual integer/half-integer mismatch labels in these local cofinal coefficients.

In particular, if D_perf(h)=min_(M perfect) ||delta_M(h)|| tends to infinity along ANY sequence of comparable h, then (5),(7) prove Z_h ||T_h|| ->0 even when D_perf grows slower than every J^alpha. Quantitatively it is bounded by C(1+D_perf)^-beta+C J^-eta0. If bounded mismatches persist, a subsequence may have each relevant finite mismatch tuple fixed (the nonempty finite alternatives are discrete); each escaping tuple has vanishing norm by (5). The remaining whole pressure is the maximum of the corresponding nonescaping genuine charged coefficient pressures. This identifies exactly what remains in an arbitrarily slow approach to a matching equality chamber. It does not calculate these numbers for every fixed nonzero delta nor guarantee any of them is positive. The all-zero mismatch numbers previously proved positive are included. The arbitrary hierarchical h family with no common large scale is covered instead by AllEquatorMatchingSummability.

## 5. Exact leading native pair composition when seam charges stabilize

The actual native pair of two adjacent four-cubes has all its individual equator h colors on the true outer boundary, as independently audited in EPRLNativePressureSeam. Use any comparable such boundary h arrays. For a pair of matching sectors (M_L,M_R) the actual shared facet contains the same eighteen physical triangles of section 6 in all-perfect-matching-pressure. All six h-to-ordinary triangles on each direction force the receiving/giving matching side to be high, and the six remaining ordinary-to-ordinary triangles require the two selected-high indicators to agree. If any of these conditions fails, the true low-sector physical seam projections are orthogonal for K=o(J). This is an exact zero of the composed compressed term, not a dynamical selection.

For a compatible high/low status list there are extra *actual charge* constraints, not independent colors. On every selected shared ordinary-to-h triangle, let a be its chosen reference from the matching cell and h the fixed true opposite equator spin. The local offset is forced to sigma=h-a by that real boundary equality. On a selected shared ordinary-to-ordinary triangle with the two chosen references a_L,a_R, their physical common label implies

    a_L+sigma_L=a_R+sigma_R,
    sigma_L-sigma_R=a_R-a_L.                           (8)

A real large mismatch in any of these seam shifts forces a large ordinary neighboring color by its true two-end Gauss polygon. Equivalently in the uniformly tight charged low sectors it leaves the finite low window when the seam shifts exceed O(K). Thus if any such seam shift tends to infinity along a sequence, that compatible matching pair's normalized contribution tends to zero, **without a rate restriction**, from the two uniform finite-window tails (4) and their norm-convergent physical approximants (6). The same holds if either local delta tuple escapes by (5). This is stronger than a one-step macro mismatch estimate and is again not an observation on the intermediate cut.

For fixed bounded mismatch tuples and fixed bounded values of the seam shifts in (8) (pass to a subsequence to stabilize their discrete values and, when needed, the finite spin parity convention), the exact low-sector composition has a genuine limiting operator. On every fixed ordinary/radial low cap window use the genuine finite shared color label constraints (8) and the h imposed values; the ordinary small shared colors are identified exactly as before. The two caps on a common cut tetrahedron have the same four physical spin labels and the same two high triangular faces if their status list is compatible. Thus their true common normalized invariant is transported through the same coupled high-pair/low-pair basis with the actual compact dual phase. Choosing that common physical tag basis before taking either local limit identifies their fixed finite low ranks exactly; the residual phases of exchanging ordered legs are the usual fixed charge/rank phases with a fixed parity convention, or equivalently the ordinary unitary change on both tensor occurrences. There is no overlap approximation between distinct physical tag spaces. Copies, merges and the equal-label restrictions are precisely the previous norm-one intercut maps in these stable bases.

For fixed low K these are therefore the exact limiting finite cut maps and the ordinary finite matrix contraction of A_(M_R,delta_R,K) and A_(M_L,delta_L,K), with the remaining actual exterior spectator labels identified as in the real pair geometry. The stable exterior spaces retain all charges/ordinary color and tag labels allowed by the physical boundary triangles, including a chosen high reference label if that triangle belongs to the matching exterior. Different matching pairs can lead to the same exterior high indicator and then must be summed coherently in the same stable exterior block. They need not provide an orthogonal direct sum on the exterior of the entire pair. One may choose for each physical high exterior triangle an arbitrary one of its incident high references when defining its stable shift; the other allowed references differ by the fixed finite charges already retained. These are unitary coordinate changes on that fixed label register.

Now remove the finite low window. The local compact norm tails (4),(6) and genuine norm-one cut embeddings bound the true pair composition error by C K^-beta plus its finite-J norm-comparison error, by the elementary two-factor telescoping identity. In a fixed pair the local operators may have spectator identities, but once both cubes are processed every initial tetrahedron is consumed and each final produced, so the finite-window approximation has finite rank on its stable exterior space. Taking K to infinity gives, for each stabilized compatible matching pair, the compact operator defined by the original physical seam contraction of the two complete T_inf^(M,delta). Summing the finitely many stabilized compatible pairs, and dropping incompatible or escaping ones by the estimates above, proves the exact leading **two-cell operator norm convergence** under these subsequential stable charge identifications:

    (Z_hL Z_hR) U_pair -> sum_(stable compatible matching pairs)
           their actual complete charged cut composition.

This is not the product of their pressure numbers, nor the maximum of all individual pressures. It is a genuine limiting finite sum of composed bounded compact operators with the true common color/tag contractions, whose norm and possible cancellations have not been calculated. It keeps all actual intermediate ordinary colors and tags, by removing the finite low cutoff in the derived norm limit rather than postselecting a low-spin path. It applies to arbitrary true external Hilbert inputs through these norm comparisons. The same finite-product argument works for a fixed two-rank region whose equator labels are actual boundary data, with the actual incidence maps of the layers; uniformity in a growing cell number would require controlling the resulting accumulated comparison errors.

The exact equal-h pure (2,3) to (1,2) bivalent-compatible seam of the previous result is one example with stable offsets zero. The formula constructs its true leading pair operator, but a nonzero norm lower for that compatible sum is still a distinct signed-amplitude question. Generic affine nominal matchings violate the status constraints and have the previously audited suppression. Curved native mismatch signals can additionally force disappearing local delta or seam shifts. No fixed local pressure calibration is being used to declare the actual full arbitrary-history four-volume's total normalization. In a deeper region with interior equator colors one must still apply the true all-equator summation/composition theorem rather than fixing those interior data from a desired metric.

## Verification boundary

AllChargedMatchingPressure.lean records the exact two-endpoint physical spin constraints, common magnetic charge difference and actual seam equality algebra. The analytical comparison is the genuine permuted local finite-power charged proof, uniform compactness bootstrap, strict whole-shell norm bounds and norm-one physical intercut maps already established. No unproved finite-J CP property, positivity for arbitrary fixed delta, numerical order of matching pressures, nonzero signed compatible pair, or continuum GR dynamics is inferred.