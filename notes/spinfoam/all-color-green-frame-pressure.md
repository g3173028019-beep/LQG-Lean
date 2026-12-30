[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine arbitrary-input EPRL pressure via all-color side routing and the Green-weight carrier frame

The full original fixed-h Lorentzian EPRL 24-flag operator, with actual identity sewing and ordinary face weights, has a stronger source-free upper than weak-spherical-frame-pressure.md:
\[
       \|T_h\|\le C_\epsilon J^{-373/9+\epsilon}
                         \operatorname{polylog}(2+J)
       \qquad(\epsilon>0).
\]
Here each actual conserved h_t is comparable to J. The original matched-family lower cJ^-48 is unchanged; the residual exponent gap is 59/9 (~6.556), not a closed principal-pressure theorem. All arbitrary input/output colors, radial hierarchies, true tag spaces and original noncompact integrations are present. At the completely macro comparable shell, the new direct all-color route separately yields J^-44+epsilon. The whole displayed result uses a single fixed geometric interpolation with the already proved full K4 route, not a restriction to that shell.

## 1. A singular positive frame from the exact H³ Green function

Use the same positive minimal-K projector P_x^j and true principal-series carrier as global-minimalK-projector and weak-spherical-frame-pressure. Normalize hyperbolic volume by dμ=sinh² r dr dΩ/(4π). For g(r)=coth r-1>0, the radial derivative is -csch²r. Its radial flux is exactly -1, so -Δg=δ_o (in unnormalized standard volume the corresponding numerical constant is 4π). The function is harmonic outside o and locally integrable, with large-r decay e^-2r.

Define M_g=∫g(r)P_x^j dμ as a positive form. For each true finite K-type V_l it is scalar m_l by K covariance and multiplicity one; the form and required derivatives exist on smooth K-finite tests as in the weak-frame proof, since g is locally integrable and exponentially decreasing and each boosted compact-section coefficient is C phi(r) on compact parameter intervals.

For f_l(y)=Tr(P_l P_y^j), the trace of the translated form is the radial function F_l(x)=∫g(d(x,y)) f_l(y)dμ(y). Its Laplacian at the origin is -f_l(o)=-d_j 1_{l=j} by the distributional Green identity. Differentiation can alternatively be taken on the smooth boosted K-finite test f_l after shifting the integration variable, using exactly the existing dominated differentiation argument. Radial symmetry gives in a unit boost direction F_l''(0)=-d_j 1_{l=j}/3. Thus the previous exact K-type double-commutator recurrence becomes
\[
 c_l(m_l-m_{l+1})-c_{l-1}(m_{l-1}-m_l)=d_j1_{l=j}/6,
 \qquad c_{j-1}=0 .
\]
The cumulative sum is d_j/6>0 for every l>=j. Hence every c_l>0 and the m_l are decreasing and nonnegative. The minimal value is
\[
 m_j={1\over d_j}\int g(r)||T_j(o,x)||_{HS}^2d\mu(x)
     \le C{\log(2+d_j)\over d_j}.
\]
At small r use g(r)~1/r and the real Cartan bound ||T_j||HS²<=min(d_j,C/r²), split at r=d_j^-1/2. At infinity the uniform Cartan estimate sinh²r||T_j||HS²<=C(1+r)² multiplied by g is integrable. Monotone positive forms then extend the bound to the entire principal carrier.

In particular the actual singular weighted frame
\[
 \left\|\int_{\{d(x,B)\le1\}}{P_x^j\over d(x,B)}dx\right\|_{\rm op}
       \le C \log(2+d_j)/d_j
 \tag{1}
\]
holds about every centre B by isometric translation. For the full weight q_B(x)=phi(d(x,B))(1+1/d(x,B)), use g at short distance and the ordinary positive phi frame at long distance, so the same bound holds with q_B in place of the local reciprocal distance. This avoids paying the dimension-power loss of a rough small-ball split. (Independent audit confirmed the Green recurrence and single-carrier integral.)

## 2. Actual all-color route through the three ordinary side tetrahedra of one flag

Root the genuine K5 flag at its source cap A. Its other cap is B, fixed puncture dimension h on AB, and its three sides are sites i=1,2,3. The input slice dimensions m_i on A--i are temporarily fixed, the outgoing n_i on B--i are in prescribed dyadic bins, and the three real radial edge dimensions r_i are opposite to side i. Each side invariant couples m_i,n_i and its two actual incident radial spins. All of its tag choices are included. Every Lorentz normal is temporarily in a severe root-relative radius L=C_N log(2+D), D the maximum physical dimension in this box. The actual K5 ten-spherical-function tail restores these omitted terms as a D^-N error even after all finite magnetic/colour/tag counts, since those grow only polynomially. Choose N arbitrarily large once; all weaker weights below are chosen after this fixed radius coefficient.

There is a different local operator orientation from the 2|3 K4 estimate. At an even flag all physical side tags are OUTPUTS, the whole source cap A is INPUT and the whole output cap B is OUTPUT. The outgoing n_i colours are also recorded together with those side tags. The following three side maps, with the three internal radial edges routed as an acyclic triangle, form the true operator between the tensor of source magnetic spaces and the direct sum of all outgoing magnetic spaces and all side tags. This routing is only the order of true tensor contractions inside one vertex. Compact dualities and the antiunitary on the principal carrier take the actual oriented spin cups to identity Hilbert pairings; no partial transpose is used. At the odd flags the reverse map is used, with n,m reversed.

### Source side of the radial triangle: both radial carriers OUT

At this site take fixed m and fixed radial dimensions r,s. The outgoing n labels and all side invariant tags alpha are included. The side invariant is the corresponding real four-leg normalized singlet \(\iota_{m,n,r,s,\alpha}\), considered as a map from V_m to V_n tensor V_r tensor V_s. Before integrating its normal v project the n endpoint onto its true B normal. The direct-sum map W(v): V_m -> direct_sum_{n,alpha} V_n(B) tensor V_r tensor V_s then has the exact positive squared norm matrix given by the partial trace over n,r,s of the sum of the projected invariant densities. The reduced operator on m,n **before projection** is
\[
 \sum_\alpha \operatorname{Tr}_{r,s}|\iota_\alpha\rangle\langle\iota_\alpha|
    =\sum_{\ell\,{\rm common}}\Pi^{m,n}_\ell/d_\ell
    \le I_{m,n}/(1+|d_m-d_n|).
 \tag{2}
\]
The two-leg SU(2) coupling has multiplicity one; the exact normalized singlet between the two copies of V_l gives its projector divided by d_l. No use is made of an unnormalized intertwiner. For every B,v, (2) therefore proves
\[
 ||W(v)||_{\rm op}^2 \le
     \sum_{n\ {\rm allowed}}\frac{||T_n(B,v)||_{HS}^2}{1+|d_m-d_n|}.
 \tag{3}
\]
The true polygon bounds n by m+r+s. The harmonic sum over its actual integer dimension differences is O(log(2+D)). It is legitimate to restrict n to any prescribed bin or difference interval. By the actual uniform Cartan HS bound, (3) is <=C log(2+D) q_B(v)^2 using the q_B of (1); no new factor proportional to the dimension of the n-bin or side-tag rank is present.

The source side is the integrated map
\[
 \int [\oplus_{n,\alpha} I_{V_n(B)}\otimes E_v^r\otimes E_v^s]\,
          W(v) T_m(v,A)\,dv
\]
with the two radial principal outputs, all actual n and tags. Apply frame Cauchy in v, using the scalar q_B(v) once in each squared integral. The input frame T_m(v,A)†T_m(v,A) is the true compressed P_v^m; the output adjoint squared norm is bounded by the product radial projections, dominated by either one. Equation (1) gives the actual source-side operator norm
\[
       C\,\operatorname{polylog}(2+D)/\sqrt{m\max(r,s)} .
       \tag{4}
\]
The map includes all n,alpha jointly, so it is not a bound on an individually prepared output shape.

### Middle side: one radial IN, one OUT

The true normalized invariant across (m,r_in)|(n,r_out) is the block
\[
 R_{m,n,\ell}=C_{\ell}^{n,r_{\rm out}} U_\ell
                   (C_{\ell}^{m,r_{\rm in}})^\dagger/\sqrt{d_\ell}.
\]
For fixed m and r_in,r_out, the output row includes every allowed n and every common intermediate l as a recorded tag. The actual orthogonal l sectors of the incoming m,r_in tensor imply
\[
 \sum_{n,\ell}R^\dagger_{m,n,\ell}R_{m,n,\ell}
  =\sum_\ell {\#\{n\ {\rm allowed\ for}\ \ell,r_{\rm out}\}\over d_\ell}
            \Pi_\ell^{m,r_{\rm in}}\le I .
\]
The interval of allowed n contains at most d_l values, independent of both other physical dimensions. This is a true direct-sum contraction over all outgoing side labels, not a sum of separately normalized rows.

The integrated middle side acts on the projected incoming m and principal r_in, with outgoing projected n and principal r_out plus the actual direct-sum tags. Retain both endpoint op envelopes phi_A(v) phi_B(v); put this product in each of the two squared radial-frame Cauchy integrals. For any small fixed delta>0,
\[
  \phi(r_{Av})\phi(r_{Bv})
        \le C_\delta e^{-(1-2\delta)r_{AB}}w_{1-\delta}(r_{Av}),
\]
by r_Av+r_Bv>=r_AB and exponential bounds on the two phi factors. The complementary spherical frame of weak-spherical-frame-pressure.md applies about A. Thus the real middle side operator norm including every n and tag is
\[
        C_\delta e^{-(1-2\delta)r_{AB}}/
                          \sqrt{r_{\rm in}r_{\rm out}} .
        \tag{5}
\]
Neither large cap normal is fixed to a compact radius: the explicit A--B spatial decay is essential for its final full integration.

### Sink side: both radial carriers IN

Split the same normalized invariant across its outgoing n leg. At fixed incoming m,r,s the true decomposition of V_m tensor V_r tensor V_s into n and multiplicities is an orthogonal direct-sum isometry. The normalized individual invariant's matrix has the external 1/sqrt(n) factor. Thus with all outgoing n in their dyadic bin the finite magnetic direct-sum row norm is <=C/sqrt(n_bin). Integrate the actual row between the three incoming representations (m projected at A, both radial principal carriers) and the n outgoing projection at B. Cauchy and the existing weak spherical frame on the largest input and on each n direct-sum output give
\[
       C_\epsilon D^\epsilon/(n_{\rm bin}\sqrt{\max(m,r,s)}).
       \tag{6}
\]
For this step the severe cutoff above permits unweighted frame integrals on the ball with any prescribed small D power loss: on the ball every centre A,B is at distance O(L), and w_sigma>=c exp(-(1-sigma)O(L)); choose sigma near one. Root-projected frames are compressions of the same positive principal-space frame, so direct-sum n and multiplicity indices introduce no count.

### Compose the real three sides, and fuse the direct h carrier

For any source-middle-sink order of the three side sites, the genuine radial triangle has three internal wires: source sends one to middle and one to sink; middle sends its outgoing radial to sink. Compose the actual row maps (4)-(6) in this order, tensored with identities on already produced n/tag outputs and unconsumed input m spaces. All three radial principal carrier slots pair exactly once with their physical duals, so this is the same original closed radial triangle, with no extra trace or norm of an infinite-dimensional cup. Its result G(B) maps the entire tensor of three m magnetic spaces into the direct sum of the triples of n(B) magnetic spaces along with all side tags.

At fixed m tuple the source A cap is a normalized SU(2) invariant across h and the three m: its matrix is I_A/sqrt(h_dimension), I_A is an isometry from V_h for any unit tag superposition. Likewise the target B normalized cap matrices I^B_{n,beta}/sqrt(h_dimension) use mutually orthogonal multiplicity ranges for different beta at fixed n. The direct physical AB transfer has SVD T_h=sum sigma_l |u_l><v_l|; its compression between the source and target caps supplies exactly 1/h_dimension. For every fixed unit v_l, target vectors I^B_{n,beta} v_l are orthogonal in their own n and beta, and the side tags are already the mutually orthogonal recorded output blocks of G(B). Therefore the l² norm of the complete output color/tag array for each singular component is <=||G(B)||op. Summing its actual positive singular values bounds the true local full-array norm by
\[
          \|T_h(A,B)\|_1 \|G(B)\|_{\rm op}/d_h .
          \tag{7}
\]
This is a one-sided norm from any unit true source tag, not a fixed source matrix element bound. The actual adjacent flags later use all side tags as input/output. For different input m color triples their m registers are copied to the actual side outputs at an even flag, so the local map is an orthogonal direct sum in m (norm supremum), never a count of possible sources.

Integrate B after (4)-(7). The true direct h trace norm is <=C/sinh²(r_AB/2) for positive spin, bounded near zero also by d_h; spin zero has the actual spherical coefficient. Combined with (5), near zero is locally integrable and infinity on the severe ball costs only log factors times an arbitrarily small D^{epsilon} loss. Choose delta sufficiently small after fixing L. Then restore the original full normal tail already described. This yields the genuine complete local map bound with all n and all side tags, log gain
\[
 G_{\rm fwd} = h + \max_{(i,j,k)\,\mathrm{permutation}}
 [m_i/2+\max(r_j,r_k)/2+(r_k+r_i)/2+n_k+
                \max(m_k,r_i,r_j)/2],
 \tag{8}
\]
using dyadic logs, where i=source,j=middle,k=sink. For each permutation the middle consumes r_k and produces r_i. Fixed harmless O(1) log errors and arbitrary D^{epsilon} are as above. This proof removes the complete ordinary cap-colour count in this route rather than replacing it by an unverified independent spin probability argument.

## 3. Global exact operator and same-shell cost

For fixed genuine radial tuple, copy each source color along its two actual adjacent flags, with the copy into the correlated Hilbert direct sum an isometry. Give all physical side-tag wires the flag parity orientation even->odd. At each even flag use the just-proved local map A->B+C+D+E on actual color registers; at each odd flag use its physical reverse with m,n interchanged. The side wire carries the genuine matching m,n labels and tag, so the two endpoint copies impose equality and its pairing is the orthogonal identity. Merge the actual target color copies by the adjoint isometry. The two-layer even/odd contraction thus bounds the entire arbitrary-input cap operator with no tag or exterior color multiplicity. All true ordinary/radial difference-shell constraints of the prior K4 proof can still be imposed: with fixed incoming local color and radial tuple, they are merely local outgoing complete-color projections (including the pairwise within-cap comparisons), while incoming constraints restrict the direct sum of sources. This ensures both routes bound the **same** original shells. Reversing the entire parity orientation gives the other valid overall bound and averaging their exponents gives local G_new=(G_fwd(m,n)+G_fwd(n,m))/2.

The remaining true face weights cost
\[
 C_{\rm new}=r_1/3+r_2/2+r_3/3+\tfrac14\sum_i(m_i+n_i).
\]
Here each radial is still counted independently in a dyadic sum (spin count and face weight), distributed across its four or six genuine flag occurrences. No gain from fictitious radial orthogonality is used. The usual exterior half-face weights are at their actual two-occurrence shares. In particular there is **no** additional g_m/g_n or c_m/c_n exterior color count. At the entire comparable macro shell all ten logs equal H+O(1); (8) gives 9H/2, and C_new=8H/3, hence raw margin 11H/6 per flag or 44H on the physical band. However the theorem below does not assume this comparable region.

The older weak-spherical-frame K4 route gives independently its true G_old-C_old on the same 59-coordinate shells, still with its real Schur and Shearer counts. The original spin histories remain signed in both. For any chosen shell take the fixed global geometric mean: order 1/6 for the K4 shell norm and 5/6 for the new direct all-color route. This is merely interpolation between two upper bounds on the same original complete shell operator. The independent radial count in the new bound and the conditional radial count in the old one are not applied simultaneously to a single count; their costs are blended in the corresponding proportions. At the actual parity graphs the old and new exponents each sum their own exact local margins; a fixed convex combination preserves that property.

## 4. Full physical pressure exponent, exact finite guard

Introduce just two more nonnegative log coordinates \(G_A^{new}, G_B^{new}\) in the earlier 59-coordinate physical ledger. Each actual permutation i,j,k in (8), with either choice of the source radial maximum and any of the three sink input candidates, is an affine lower gain row for the corresponding new coordinate. Thus all those rows are physically valid simultaneously, without assigning any new independently counted spin. The same three radial-order representatives and actual exchange of ranks 1 and 3 suffice. Also include the real cap polygon branch \(h\le m_i,h\le n_j\) for at least one i,j; their uniform dimension-log slack is harmless.

For every one of the 27 physical local branches the exact reconstructed rational Farkas certificate proves
\[
 \tfrac16(G_{\rm old}-C_{\rm old})
       +\tfrac56(G_{\rm new}-C_{\rm new})\ge 373h/216 .
\]
This is a genuine 61-coordinate inequality with unbounded scales and actual comparison bins, not a numerical finite-spin fit. The companion replay rebuilds all old and new physical rows without an optimizer, checks the rational coefficient identity exactly, and emits the sparse integer identities checked in Lean. Each inequality multiplier is nonnegative. The no-carry integer budget is 3*45100+65648<2^32.

Restoring all 24 true flags gives 24*373/216=373/9 in log J. As before, use an arbitrarily small fraction of the independent old all-log coercive inequality to sum every unbounded radial/exterior and difference dyadic shell. Choose the independent arbitrarily small power losses in (4)-(7) and the weak K4 frame near-tail estimate sufficiently small to absorb them with that strict coercivity. The original signed-operator radial triangle inequalities and true row/column or complete-array norm bounds give the displayed full norm theorem.

**Scope.** The Green-weight frame, actual source-middle-sink complete-color/shape Hilbert route and all group integration estimates are analytic. The 27 exact local rational coefficient identities and their arithmetic pressure exponent are kernel-checked. The original h fixed-source radial tightness is a distinct stronger fact on the small-input corner, and the full pressure upper here makes no tight-input assumption. There is still an actual 59/9 exponent gap to the physical matched lower and no claim that the full Perron coefficient is already identified. Both routes concern the real ordinary Lorentzian EPRL model and its true complete color/shape sums, not an additional proper-vertex or geometric-closure projection.
