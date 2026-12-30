[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Weak spherical projector weights and a full original high-input pressure upper

This is a source-independent all-tag improvement in the genuine finite-spin Lorentzian EPRL 24-flag band, with every cap/radial colour and every original group integration. For every epsilon>0 and fixed comparable h-family, the full original transfer norm obeys
\[
     \rho_h=\|T_h\|\le C_\epsilon J^{-31+\epsilon}\operatorname{polylog}(2+J).
\]
It replaces the old all-input J^{-7+epsilon} bound of radial-cross-shell-pressure.md / all-puncture-pressure.md. In the actual matched family the known lower remains cJ^-48; the exponent gap is genuinely reduced from 41 to 17 powers, not closed. The result does not rely on any small incoming ordinary colour or a finite-h high-normal window.

## 1. Complementary spherical weights, before applying to magnetic carriers

For 0<sigma<1 set w_sigma(r)=sinh(sigma r)/(sigma sinh r), with value one at r=0. It is positive and has large-r decay exp(-(1-sigma)r), however weak this decay is. Its spherical product identity in H³ follows by the law of cosines: at fixed r,t the angular mean of w_sigma of the mutual distance is the integral of sinh(sigma u)/sigma between |r-t| and r+t divided by 2 sinh r sinh t. This equals w_sigma(r)w_sigma(t). Also w_sigma''(0)=-(1-sigma²)/3.

For a true minimal principal-series carrier define the weak positive form
\[
 M_{j,\sigma}=\int_{\mathbb H^3} w_\sigma(r) P^j_x\,dx,\quad P_x^j=E_x^j(E_x^j)^\dagger .
\]
On finite K-types it is scalar m_l by rotation covariance and multiplicity one. The integral here is finite on each such test form: the fixed smooth K-finite compact sections' matrix coefficient bound is C phi(r), so w_sigma phi² is H³ integrable. Fixed-order boost derivatives of such finite K-type vectors remain suitable smooth compact sections, giving the same domination on compact boost intervals. Apply exactly the positive trace/double-commutator recurrence of global-minimalK-projector.md, now using the proved w_sigma product rule and w_sigma''(0). If c_l is the squared HS norm of the true boost generator's adjacent K-type block,
\[
 c_l(m_l-m_{l+1})-c_{l-1}(m_{l-1}-m_l)
     =(1-\sigma^2)d_l m_l/6,\qquad c_{j-1}=0.
\]
Every m_l>=0; m_j>0 since the minimal projector is nonzero near the identity. Summing the recurrence shows that c_l>0 and m_l decrease for all l>=j. The minimal value is the exact trace m_j=(1/d_j)\int w_sigma(r)||T_j(r)||HS² dx. The uniform true Cartan bound sinh² r ||T_j(r)||HS²<=C(1+r)² makes it <=C_sigma/d_j, uniformly in the real EPRL Immirzi parameter. Therefore by density and monotone positive integration,
\[
        \|M_{j,\sigma}\|_{\rm op}\le C_\sigma/d_j.       \tag{1}
\]
No asserted uniform constant as sigma->1 is needed. We select one sigma strictly below one for any desired fixed loss.

## 2. Root-projected Hilbert--Schmidt gain on a genuine matching pair

Use the original fully integrated K5 2|3 splitting of one-fixed-face-root-flattening.md and full-macro-area-window-operator-bound.md. At a nonroot site its genuine matching edge has dimension m; its two rim labels have largest dimension A; its root spoke has dimension b. Set D to the maximum of all real vertex dimensions. The same cutoff on all four nonroot normals at radius L=C_N log(2+D) is used for every estimate in this paragraph. The true full normal error is O(D^-N) at arbitrary fixed normalized tags, with the polynomial tag dimension admitted exactly as in the existing all-tag proof. The final error can always be absorbed into the displayed polynomial denominator; there are no cut normals in the theorem.

At this site the normalized invariant is C_m/sqrt(m), where C_m:V_m->V_{a1} tensor V_{a2} tensor V_b is the true Clebsch isometry. For any unit normalized intertwiner superposition the normalized invariant's b marginal is I_b/b. Thus the positive trace identity
\[
  \operatorname{Tr}_{a1,a2}(C_m C_m^\dagger)= (m/b)I_b
\]
holds, including all phases and the given arbitrary tag. The original integrated normalized tensor (a map from H_m to the two rim principal carriers and the root magnetic output) is
\[
 B/\sqrt m=
   \left[\int_{r\le L} w_\sigma(r)^{-1/2}
    (E_x^{a1}\otimes E_x^{a2}\otimes T_b(o,x))\,C_m\,(\cdot)(x)\,dx\right]
      (\mathcal R_m^\sigma)^\dagger/\sqrt m .
\]
Here R_m^\sigma integrates w_sigma^{1/2}E_x^m from the direct integral. The bracket is precisely an integral row A_i from L²(ball;V_m). Its HS norm squared is the kernel trace integral, which by the exact b marginal and rim isometries is bounded by
\[
 (m/b)\int_{r\le L} w_\sigma(r)^{-1}||T_b(o,x)||HS²dx
   \le C_\sigma (m/b)(1+L)^C e^{(1-\sigma)L}.
\]
Use (1) on the real matching input frame and its true factor 1/sqrt(m). For any desired delta>0 choose sigma sufficiently near one **after fixing the normal-tail coefficient C_N** and absorb the fixed log factors. The actual normalized site HS bound is then
\[
        \|B/\sqrt m\|_{HS}\le C_\delta D^\delta/\sqrt{mb}.
        \tag{2}
\]
This is a uniform bound on any unit tag superposition, not a sum over those tags. It is the general all-input version of the projector-before-frame idea in all-radial-tight-input-pressure.md, with the weaker radial weight permitting restoration of the full root-relative integral at arbitrarily small power loss.

The old actual normalized site op row is C/(m sqrt A) and the old normalized HS row polylog/sqrt A. In a matching pair (i,j), choose one for op and the other for the new HS; their common principal-series magnetic transfer is the same exact unitary dual sew as before. The corresponding pair HS bound is
\[
      C_\delta D^\delta/(m^{3/2}\sqrt{A_i b_j})
        \tag{3}
\]
or its opposite orientation. The old bound C polylog/(m sqrt(A_i A_j)) also holds for the same pair. All-tag pair synthesis is valid with (2) replacing the previous fixed-superposition normalized HS bound: the old operator row acting on the entire direct sum of tag multiplicity copies is unchanged, and the sum of squared norms of arbitrary unit coefficient slices is at most one. In particular the HS superposition of the opposite site may be formed before the row contraction. The true root tag's recoupled matrices and their orthogonal domains/ranges remain the same; exact 2|3 all-tag flattening and its root intermediate-spin inverse square-root gain are inherited. Neither a new tag multiplicity nor a fake orthogonal radial history is introduced.

For each of the two nonroot K4 matching edges, the selectable log denominator gains are thus
\[
    \log m +(\log A_i+\log A_j)/2,\qquad
    (3/2)\log m +(\log A_i+\log b_j)/2 ,
\]
including the swapped row choices. Since an actual rim maximum dominates either its two edges, one may choose any of those log lower bounds to form linear inequalities. Multiply the two true pair norm estimates, tensor the exact rim-slot permutation with the real root op, and restore the severe tail. The finite polynomial loss D^{delta} is arbitrary. Every estimate remains in the same original vertex normalization.

## 3. All-input exact local ledger

Keep the complete genuine 59-coordinate physical difference-shell ledger of paired-color-shell-tail.md. Its G is the actual 24 translated inversion-order local tag frontier average, including the two end bends. Its C includes radial faces and conditional radial counts, actual input/output half-face factors, and the genuine correlated ordinary 36-colour Shearer counts. We add only the rows of §2 at each original allowed root and opposite matching, with every legitimate root difference gain in that existing ledger. There is also a true elementary cap-polygon branch missing from the earlier unrestricted optimization: the physical A cap has h and m_1,m_2,m_3, so max m_i>=h-O(1) in log dimensions, and similarly max n_i>=h-O(1). This gives 3×3 physical branch choices h<=m_i and h<=n_j after the uniformly bounded dyadic slack. Branches may overlap, but for upper-bounding any given original shell one of them must hold. Nothing is required of the radial spin orders beyond the existing three order representatives and their true rank-one/rank-three exchange.

The exact 27 finite Farkas records check
\[
                  G-C\ge(31/24) h
\]
on every physical branch, for the same genuine 59 coordinates. The companion replay reconstructs every original row, the two complete selectable matching gains, the original root gains, the two genuine new branch rows, and all rational coefficient identities. It requires no optimizer. Positive integer coefficients and the packed no-carry identities are checked directly in Lean; row/goal column budget is 3*43060+25544<2^24. These certificates are not a numerical extrapolation from a spin box. They impose no assumption of comparable ordinary labels: the 59 variables range over unbounded nonnegative exact log sizes and true difference bins. Bounded dyadic rounding and actual cap dimension constants affect only fixed factors.

Summing over the real 24 flags gives margin 31 log_2 J. To restore the genuine independently unbounded shell coordinates, combine this new margin with an arbitrarily small positive fraction theta of the old independent all-log coercive margin 47 h/408+(sum m+n+r)/51 per flag, already proved in paired-color-shell-tail.md. That old margin remains simultaneously valid since it bounds the same original integrated operator. The improved row proof's per-vertex D^delta factor can be absorbed by choosing delta sufficiently small relative to theta, leaving a strictly positive inverse power of the maximum shell dimension. All true dyadic ordinary/radial and difference-bin indices have polynomial shell count, since the actual comparison bins are bounded by h plus the largest physical log dimension. Summation then gives the asserted J^{-31+epsilon} full operator norm upper with all signed radial histories and source/target Hilbert spaces exactly as in the previous proof. No magnetic wedge sum or reflection-positive Kraus history is converted to a positive probability measure.

**Scope.** This is a full arbitrary-input, arbitrary-output norm upper, unlike the complementary tight-source all-radial estimate. It still leaves the actual matched-family exponent gap to the J^-48 bivalent lower, and does not decide the unrestricted leading pressure coefficient. The complementary spherical integral, real representation recursion and endpoint HS frame identity are analytic. Lean verifies the 27 finite rational coefficient identities without an optimizer. The supplied paper 77's normalized Schur partial trace is the same legitimate compact identity used in (2); neither that paper's fixed-colour edge star nor its rank separation is assumed for this band.
