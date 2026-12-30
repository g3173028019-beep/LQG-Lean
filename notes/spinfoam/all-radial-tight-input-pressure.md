[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All fourteen original radial histories from a tight source, including simultaneous matched-colour collapse

Fix the original reflected Lorentzian EPRL 24-flag band, ordinary identity sewing, linear closed-face weight, fixed real gamma, and the genuine matched equatorial dimensions comparable with J. Let P_{J,K} be its actual full source projection onto ordinary dimensions <=K<=c_0 J, with all source shapes and all physically allowed matched offsets. Write Z_J asymp J^48 for the same normalization as CP17. Define Phi_J^{rad max >= R} by restricting the **actual fourteen independently summed radial dimensions**, and nothing else. Then for some fixed positive epsilon and fixed finite C_1, C_2,
\[
 \|Z_J\Phi_J^{\mathrm{rad\ max}\ge R}P_{J,K}\|
 \le C(1+K)^{C_1}(1+\log(2+J+R))^{C_2}R^{-\epsilon}.
 \tag{1}
\]
The sum is the original signed amplitude; the norm is the full output Hilbert norm, with every physical outgoing colour and shape and every Lorentz normal. No condition on how many of the matched output dimensions collapse, nor on their relative scales, survives. The result is a tight-input estimate, **not** a proof that arbitrary high-input states have no competing pressure.

## 1. A stronger genuine projected-row Hilbert--Schmidt estimate

Use the notation A,B,C,D,E of dense-all-normal-finite-pressure.md. The actual input cap A and matched side C are connected by u comparable to J and AB=h_t comparable to J. The two incoming ordinary legs A--D,A--E are bounded by K and are resolved into their actual CP1 rays and finite magnetic components. Root at C. At fixed rays, temporarily specified source basis and ordinary-side tags, and a fixed unit cell for every Lorentz normal, define X=d_{CD}, Z=d_{CE}, Y=d_{DE}, D'=d_{BD}, E'=d_{BE}. The source low rays give their usual envelope m_A,m_D,m_E; their integrations at the end supply phi_AD, phi_AE. Every small magnetic count is a fixed power of 1+K. No large endpoint is summed by a magnetic l1 bound.

Let C_mu: V_y -> V_d tensor V_x denote the compact Clebsch slice of the true normalized D invariant, with its factor 1/sqrt(Y) written outside; ||C_mu||op<=1. The exact x one-leg reduced density of the full normalized SU(2) invariant is I_X/X. Consequently the positive partial trace over the d and the missing magnetic indices satisfies
\[
 \operatorname{Tr}_d(C_\mu C_\mu^\dagger)\le (Y/X) I_X .
 \tag{2}
\]
Indeed the slice is a positive constituent of the sum of all small-leg slices whose total partial trace is exactly Y I_X/X. This is the same one-leg partial trace principle verified in the author's supplied paper 77, but here used on the true large d,x,y ordinary side rather than a bounded intermediate spin.

Fix B normal w for a moment. Write R_D^{DX}(w) for the integrated projected row from L²(Dcell; V_d tensor V_x) to V_d(w) tensor V_x(C), with kernel T_d(w,v) tensor T_x(C,v), and C_mu for the corresponding pointwise map on the direct integral. The row
\[
 A_D(w)=R_D^{DX}(w)C_\mu
\]
is Hilbert--Schmidt; equality of the squared HS norm to the integral of the finite endpoint kernel trace follows from the standard L² integral-operator identity. Multiplication by the square-integrable, bounded per-cell low-ray envelope is allowed and is kept outside in the constants. By (2),
\[
 \|A_D(w)\|_{HS}^2 \le
 \frac YX \int_{Dcell} \|T_d(w,v)\|_{\rm op}^2
                         \|T_x(C,v)\|_{HS}^2\,dv .
 \tag{3}
\]
The true middle y carrier R_D^y is the integration map for E_v^y from L²(Dcell;V_y) to the principal-series Hilbert space. Its op norm is <=C/sqrt(Y) by the translated positive unit-cell frame estimate. The fully endpoint-projected D half-row is **exactly**
\[
 \widetilde G_D(w)=A_D(w)(R_D^y)^\dagger/\sqrt Y .
\]
Consequently its HS norm is <=C/Y times ||A_D(w)||HS, not merely the unprojected one-side HS estimate from CP17. The factor of Y here is half from the positive y frame and half from the genuine invariant normalization; nothing is charged twice. The E half-row remains the op bound
\[
 \|\widetilde G_E(w)\|_{\rm op}\le
 C\,\phi_{BE}/(Y\sqrt Z).
 \tag{4}
\]
This follows by using the actual C-end z endpoint frame, the B-end e op transfer, the contractive Clebsch map and the y input frame, then its external 1/sqrt Y. Contract the common y Hilbert space by its true unitary dual; the resulting four-endpoint ordinary tensor is HS with norm <=||G_D||HS ||G_E||op. This is exactly the same K_DE(w) entering direct BC-colour fusion, before any exterior tag norm. It is not an independent norm of a different radial sector.

## 2. Second frame average with the real singular direct BC carrier

Use B dyadic output dimension B_e and define q(w)=sup_{b in its bin}||T_b(C,w)||HS. The actual uniform Cartan bound gives q(w)^2<=C phi(BC)^2 (1+1/r^2), r=d(C,w); also q(w)^2<=C B_e from unitary compression. For any v and the actual d carrier the translated frame bound on the B-cell gives
\[
 \int_{Bcell}T_d(w,v)^\dagger T_d(w,v)dw\le C(D')^{-1} I.
\]
For a B-cell at bounded distance from C, split r<=t and r>t. On the first part use T_d contraction and the locally integrable q² singularity; the integral is <=C t I. Outside use q²<=C t^{-2} and the previous op frame. Choose t=(D')^{-1/3}<=1. There is also the independent uniform bound C B_e/D' using q²<=C B_e. On a B-cell far from C use q²<=C phi_BC² and the same frame. Thus, uniformly on all cells,
\[
 \left\|\int q(w)^2 T_d(w,v)^\dagger T_d(w,v)dw\right\|_{\rm op}
 \le C\phi_{BC}^2\, \min\{(D')^{-1/3},B_e/D'\}.
 \tag{5}
\]
Near C the cell-centre phi is comparable to 1. This estimate deliberately drops B--D spatial decay altogether, allowing the entire extra D frame gain. No assumption on the two directions, no false independent angular average and no inner-product modulus substitution is made.

Apply Fubini to (3) with q(w)^2, now using the positive trace inequality (2) with T_x fixed and the actual integrated positive operator (5) on the d leg. More explicitly
\[
 \operatorname{Tr}\big[C_\mu^\dagger((\int q^2T_d^\dagger T_d)\otimes T_x^\dagger T_x)C_\mu\big]
 \le (CY/X)\phi_{BC}^2\min((D')^{-1/3},B_e/D')\,\|T_x\|_{HS}^2 .
\]
Integrate the latter over the D unit cell. The true x HS Cartan bound C phi(s)(1+1/s) is locally square integrable in dimension three and yields <=C phi_CD². Combine the actual y-frame norm and the 1/sqrt Y invariant normalization to conclude
\[
 \|q\,\widetilde G_D\|_{L^2(Bcell;HS)}\le
 \frac{C\phi_{BC}\phi_{CD}}{\sqrt{Y X}}
  \min\{(D')^{-1/6},\sqrt{B_e/D'}\}.
 \tag{6}
\]
The E op estimate (4) is uniform on that B cell. One can choose the larger of D', E' for the role of D in (6); the two other endpoints and rays exchange consistently. All these factors occur **in the same** HS norm of the original DE tensor, integrated against the original B variable.

The high A path meanwhile satisfies the already proved unit-cell inequality
\[
 \|K_A\|_{L^2(Bcell;HS)}\le C m_A J^{-3/2}\phi_{AC}.
\]
This is the CP17 proof using the A normalized high-pair matrix <=C m_A/sqrt J, its A-cell carrier frame 1/sqrt J and compressed C endpoint HS norm phi_AC; another B-cell h frame gives J^-1/2 in squared-integral norm. The direct-colour fusion includes J^{1/4}B_e^{-3/4} per flag after the two normalized multiplicity embeddings. Cauchy in the **same B variables** between this high A L² norm and (6) times (4) gives the actual per-flag high/radial and spatial estimate
\[
 C(1+K)^P J^{-2}(J/B_e)^{3/4}
 (X Z)^{-1/2}Y^{-3/2}
 \min\{M^{-1/6},\sqrt{B_e/M}\}
 \phi_{AC}\phi_{BC}\phi_{AD}\phi_{AE}\phi_{CD}\phi_{BE},
 \tag{7}
\]
where M=max(D',E'), with the displayed spatial graph for D'=M; the other choice swaps D,E. Actual small rays are restored using their original spherical product identity. The weighted B integral is the reason the larger ordinary face power is available; it cannot be deduced by applying the old unprojected HS bound to fixed B and taking its supremum.

## 3. True small matched colour CG fusion

The Bessel step in (7) uses orthogonality of the magnetic ranges of I^B_{b,s}:V_b -> V_h tensor V_s and I^C_{b,t}:V_b -> V_u tensor V_t, where s is the d,e coupled irrep and t the x,z coupled irrep. SU(2) has multiplicity one in each two-leg tensor product, so these s,t are precisely the physical B,C multiplicity tags, with their actual allowed intervals. The direct edge transfer is T_b. The factors 1/sqrt(d_b) at both invariant embeddings are already responsible for the B_e^{-3/4} in (7).

There is a second bound on the **same** Bessel array, better for small B_e. For any unit magnetic vector v in V_b, the matrix reshape of I^B_{b,s}v has op norm <=sqrt(d_b/d_h), and that of I^C_{b,t}v at most sqrt(d_b/d_u). This follows from the positive inequality |I v><I v|<=I I† and the exact single-leg Schur partial trace d_b I_h/d_h (paper 77's compact projector lemma); it holds for arbitrary magnetic superpositions, not merely extremal weights. Fix s,t and decompose T_b by SVD. Its coefficient paired against K_A tensor K_DE(s,t) is then bounded in modulus by
\[
 C(d_b/J)\sqrt{d_b}\|T_b\|_{HS}\|K_A\|_{HS}\|K_{DE}(s,t)\|_{HS}.
\]
Indeed for each unit magnetic singular vector pair the contraction is the ordinary product pairing of the two reshaped matrices with K_A and K_DE(s,t); use their two op norms and the two HS norms. The singular-value sum is <=sqrt(d_b)||T_b||HS. The blocks K_DE(s,t) are obtained by the actual orthogonal decomposition of V_d tensor V_e and V_x tensor V_z, so their squared HS norms sum to at most the original ||K_DE||HS² for fixed b. Finally the dyadic b bin has O(B_e) labels; its l² norm pays sqrt(B_e). The resulting improvement over direct Bessel is B_e²/J, before the same common normalization and all B, D, E integrations. Use the better of this estimate and original Bessel. It introduces the factor
\[
 \min(1,B_e^2/J)
 \tag{8}
\]
in (7). The low-b estimate never counts the two multiplicity labels independently, and it does not use a fixed charge vector in place of the actual output tag Hilbert space. The q(w) supremum in (5) remains uniform for both valid array bounds. Sew both flags at the actual matched side by their common compact tag: the l²(b,beta_1,beta_2) norm of the result is bounded by the product of the two l²(b,beta_i,s) norms exactly as in CP17.

## 4. All normal integration, with arbitrary scales

The spatial graph remaining in (7) is the true triangle A--C--D and the true cycle A--C--B--E, sharing AC. All six edges have weight one; all fifteen nonempty C-root cuts have crossed weight at least two (Lean finite certificate). On an auxiliary ball of radius C_N log(2+J+R_box+K), the established weighted hyperbolic cut estimate at equality is polylogarithmic. It applies to all four cell sums, including jointly escaping clusters. The omitted tail is bounded by the original ten-spherical-function K5 majorant at fixed normalized tags. Every input/output/radial spin and rank in this box is <=C(J+R_box+K) by the true polygon inequalities, and their numbers, nuclear/Frobenius tag dimensions and normalization are bounded by a fixed polynomial. Choose C_N to make the omitted original normalized contribution O((J+R_box+K)^-N) for any desired fixed N. Thus no assumption R_box>=J^lambda is needed just to restore normals. Both (7)-(8) and the K4 operator estimates below hold on the same original full flags without a leftover normal cutoff, with only polylogarithmic factors. Swapping D/E retains the same cut certificate.

## 5. The actual finite-dimensional dyadic ledger

Set h=log_2 J and use lower-case b,x,z,y,d,e for the corresponding dyadic dimension logs of the true matched output and the five ordinary/radial edges. Use w=min(d,x,y), v=min(e,z,y). At fixed source and radial tuple the two physical ordinary-side polygon constraints imply that the number of its outgoing labels in the selected dimension bin is <=C(1+K) 2^w (and analogously 2^v). Indeed the permitted interval lies between the difference and the sum of its two radial spins, widened by the actual bounded incoming spin. Width can use either radial dimension, or the output bin length, whichever smallest. Every physical ordinary colour is incident twice; therefore its half-face cost and output orthogonal count are distributed as (d+w)/4 or (e+v)/4 per flag. The ordinary side tag is at most K-dimensional because of the bounded source leg. Radial label count AND face weight cost X² per extreme, Y² per middle. Each extreme occurs in six flags and each middle in four, giving log prices (x+z)/3 and y/2 per flag. Source basis count, small incoming half faces, ordinary tag sums and all CP1 expansions contribute only fixed K powers. The large incoming/target matched fourth-root faces, charge counts and shapes are already accounted for in (7)-(8).

After the normalization J^2 per flag the radial score from (7) with just M^-1/6 is
\[
 A=-(x+z)/6-y+(d+e+w+v)/4-\max(d,e)/6 .
\]
Its charge multiplier is
\[
 Q=\tfrac34(h-b)+\min(0,2b-h)-\max(0,\max(d,e)/3-b/2).
 \tag{9}
\]
We kept the actual J/B_e power even when B_e>J. The last subtraction from the second alternative in (5) is independent of the CG gain; (8) and (6) were applied to the same array and common B integral in §§2-3.

For clean dyadic proof the log variables can be made ideal, up to a fixed multiple of log(2+K), so the largest two logs in each physical polygon are equal. Each actual side or cap polygon implies that its largest dimension is at most a fixed constant times the next largest times (1+K). Sort the finitely many local log variables, merging consecutive ones whose difference is at most that uniform additive slack. This shifts them by at most a fixed multiple of log(2+K) and makes every polygon's top two equal. This includes C=(h,b,x,z), B=(h,b,d,e), D=(d,x,y) and E=(e,z,y); h and its actual u counterpart already differ by O(1). For a matched pair one may carry out the merging with both flags' logs, so their shared variables stay identical. All formulas below are finite sums of max/min/linear expressions, Lipschitz under these shifts, and the errors exponentiate to a fixed K-power. Define collapsed if b<h in the ideal log comparison; if the physical b and h are within that additive slack either choice has the corresponding bounded-error estimate. In a collapsed pair the C and B polygons force max(x,z)>=h and max(d,e)>=h.

### Noncollapsed charges

Assume x>=z and b>=h. Then Q<=0, while the polygon inequalities d+w<=x+y and e+v<=z+y imply
\[
 A\le (x+z)/12-y/2-\max(d,e)/6\le -(x-z)/12-y/3 .
 \tag{10}
\]
For the last inequality, either max(d,e)>=x, when the stronger -y/2 holds, or the D polygon forces y>=x. In the latter case drop the last negative maximum and use y>=x. Restore x,z order by symmetry. This gives genuine strict suppression whenever either the two extreme scales differ or the middle grows; the common equal-extreme/cold-middle direction is the only remaining critical direction.

### Collapsed charges: pair of identical interpolations

Use the genuine original fully integrated K4 op norm with fixed A,D,E tags and variable C-to-B matrix H_t, as in double-hot-finite-cut-pressure / arbitrary-extreme-finite-matching. A pair of flags can be sewn with Frobenius norm <=sqrt(r_C or either r_B) ||H_1||op ||H_2||op. The shared rank is <=min(h-dimension,b-dimension,X,Z,D',E') for either flag, using the physical four-valent tag rank. The geometric mean of these two bounds allows rank cost at most one quarter log of min(h,b,x,z,d,e) per flag; no further cap count. At fixed source/radii matched b-bin labels number <=O(2^b) in this collapsed region, already sufficient. Both matched fourth-root exterior weights cost (h+b)/4 per flag. Thus using r<=b the per-flag count and face cost including the normalization is bounded by
\[
 C=2h+(x+z)/3+y/2+(d+e+w+v)/4+(h+b)/4+b/4+b/4 .
\]
For x=max(x,z)>=h and b<h, root E and match AB with CD as opposite K4 magnetic edges. Its normalized root op has inverse sqrt(E') thanks to the actual low A--E leg paired with E--B. The four remaining rim maxima give the exact log denominator
\[
 G_E=2h+x+\tfrac12(d+e+\max(b,d)).
\]
No comparability of the outgoing ordinary spins is required. If both extrema exceed h and y is below both, the true alternative root A, BD/CE opposite matching also has root op gain h/2 and
\[
 G_A=h/2+2(x+z)
\]
when d=x, e=z. Let F_K=C-G denote the chosen K4 per-flag score. The following case ledger, cleared by twelve in the companion Lean, shows that one of these allowed K4 roots always gives
\[
 2A+F_K\le h/4-4x/3+3b/4 .
 \tag{11}
\]
When y>x, keep an extra -(22/12)(y-x) on the right.

* y<z<=x: d=x,e=z,w=v=y. If z<=h choose E root. Then 12A=z-x-6y, 12F_K=3h+9b-17x+z+12y. Their sum 2A+F_K cleared by twelve is <=3h+9b-16x. If z>=h use A root: 12F_K=21h+9b-17(x+z)+12y. The same conclusion uses 3x+15z>=18h.
* z<=y<x: d=x; e<=x, e+v<=z+y and v<=e. This covers e cancellation when y=z. Then 12A<=z-x-6y and 12F_K(E)<=3h+9b-17x+4z+9y. Combined use z<=y<=x.
* y>x>=z: d=e=y, w=x,v=z. Then 12A=x+z-8y and 12F_K(E)=3h+9b-5x+7z-6y. The combined bound is 3h+9b-16x-22(y-x).
* y=x>z: e=x, d<=x, w=d,v=z. Then 12A=6d+z-13x and 12F_K(E)=3h+9b-5x+7z-6max(b,d). Use d<=max(b,d), d,z<=x.
* y=x=z: both ordinary outputs may collapse. Swap D,E if necessary so d>=e. The physical B polygon gives d>=h>=b. Then 12A=4d+6e-16x and 12F_K(E)=3h+9b+2x-6d. The conclusion uses d,e<=x.

Every estimate for the K4 side is applied to both flags' actual paired tag matrices, with independent root choice on each flag, but the same pair-level HS sewing and single true b-colour count. Thus one can take the geometric mean of the **complete paired** direct-fused bound to power 2/3 and the genuine paired K4 op/rank bound to power 1/3. It is important that this interpolation does not switch families in the two factors of a single unproved HS contraction. The ordinary colours are temporarily fixed for both pair bounds, then restored using orthogonality and the common true interval cost; radial counting factors are the same on both and need be booked only once.

For collapsed b<h, since max(d,e)>=h, (9) is bounded above by
\[
 q(h,b)=\tfrac34(h-b)+\min(0,2b-h)-\max(0,h/3-b/2).
\]
For every 0<=b<=h, exact arithmetic at its breakpoints b=h/2 and b=2h/3 gives
\[
 2q(h,b)-13h/12+3b/4\le -h/12 .
\]
Together with (11) the same 2/3--1/3 interpolated per-flag score is at most
\[
  -h/36-\tfrac49(x-h)-\tfrac{11}{18}(y-x)_+ .
 \tag{12}
\]
The last term applies by the strict-middle case; it is zero in the remaining cases. All h,b correspond to the actual matched edge of the two adjacent flags. In particular no restriction on the number of depressed matched charges is needed.

## 6. Exhaust all independent radial tiers and sum (1)

Write X_* for the largest of the eight extreme logs and Y_* for the largest middle log. The genuine matched graph on eight extremes is the connected cube/crown with twelve edges, and each middle sees two vertices of each parity, four original flags. Each extreme appears in three matched pairs. If at least one matched edge is collapsed, every such pair pays the negative anchor (12), controlling both its extremes and the middle on each of its two flags up to their maximum. From an extreme not incident to a collapsed edge take a path along noncollapsed edges to the first collapsed endpoint (the physical graph is connected). Their total difference cost in (10) controls its excess above that anchor. A middle on a noncollapsed pair is controlled by -y/3; one with all four flags collapsed is controlled by (12) and the already controlled extremes. Summing (10) and (12) gives a negative fixed multiple of max(X_*,Y_*), with the same conclusion when several disconnected clusters of collapsed edges occur.

If no matched edge is collapsed, (10) instead gives
\[
 -\tfrac16\sum_{\rm matched}|x-z|-\tfrac43\sum_{\rm middle}y
\]
on the whole band. This pays a fixed positive fraction of max(X_*,Y_*) unless both the total matched difference and total middle log are <X_*/100. In this last actual region connectedness implies every extreme log >=99X_*/100 and every middle log <=X_*/100. After absorbing boxes X_*=O(log(2+K)) into the fixed K power, every middle spin is smaller than each extreme by an arbitrarily large fixed ratio in actual dimensions. The entire three-path paired integrated K4 estimate of arbitrary-extreme-finite-matching then applies with the following precise modifications, without its bounded-middle hypothesis:

* The real ordinary output dimensions are comparable to their actual extreme path scales by the physical side polygons, now because y << x, not because y is bounded. At A the two high-path dimensions are still comparable to J.
* Root at the smallest dimension of the three path C ends, and match the other two opposite links as in that proof. Its true root pair containing A's small input wedge (or, at A, one of the two small ordinary input wedges) is paired with the B or C path of that smallest scale, giving exactly the same inverse square-root root gain. This argument never requires the E--D middle edge itself to be bounded.
* Actual matched rank and label width are precisely the previous three-path min / second-largest estimates. Its uniform paired log margin of (x+z)/3 after ordinary half faces and extreme-radial including spin counts remains valid for all b, because none of those estimates used bounded y except to compare the two ordinary path ends. Here source small, y << each extreme already provides this comparison.
* Relative to the old bounded-middle cost each ordinary output interval has O(K+d_y) labels, hence four such edges at a single middle contribute <=C K^P d_y^2 in the orthogonal output norm. The independent true radial face and label count there add another d_y². All actual ordinary-side tags remain <=K by their small incoming leg. No other factor depending on y is introduced.

Consequently the entire normalized exponent on this final region is <=-sum_extreme x+4 sum_middle y, a strict negative multiple of X_*. The argument works for arbitrarily different middles and never assumes all radials in a common comparable shell. In all cases a fixed negative epsilon times the largest radial log remains after absorbing fixed K powers. Each outgoing ordinary and matched colour lies in a dimension range bounded by C(J+K+2^max(X_*,Y_*)); the additional dyadic output bins number at most a fixed power of its logarithm. All matched tags are restored through the actual paired identities, all ordinary tag counts from K, and the arbitrary full source through its known K^30 Hilbert Cauchy. Finally sum the independent fourteen dyadic radial boxes by the triangle inequality on the **restored signed operators**, not by counting probabilities of radials. For radial maximum >=R there are polynomially many boxes per log height, giving (1) after decreasing epsilon for logarithms if necessary. The auxiliary full-normal tail is smaller and geometrically summable by its arbitrarily high power.

As an immediate physical consequence, for a sufficiently small power K=J^kappa and L=J^lambda with C_1 kappa<epsilon lambda and kappa<lambda, the **original complete** off-block ||(I-P_{J,L}) Z_J Phi_J P_{J,K}|| tends to zero. Gauss requires a radial of size >=cL whenever an outgoing ordinary label exceeds L while the source is <=K; all matched collapses and all Lorentz normals are included in that complement. The reverse off-block follows by physical self-adjointness. Together with CP17 positive-power full-offset limiting compactness this is an actual control of the nonperturbative radial part from tight sources. It does not by itself control the high-input corner on which no ordinary source leg is small, nor the unrestricted normalized Perron eigenvalue, nor assert a uniform norm bound at J-independent R after taking J to infinity without a comparison.

**Verification scope.** Lean checks the actual fifteen spatial cuts, all cleared local piecewise exponents in §§5-6, the collapsed-charge gain, and the extreme-dominant budget. The projected integral HS identity, exact SU(2) Schur partial trace, actual positive carrier-frame integrations, full signed Hilbert--Schmidt sewing, optional pair interpolation and infinite dyadic sum are analytic; their prior source lemmas and precise interfaces are stated above. The supplied paper 77's single-edge-star O(L^-1) cannot itself substitute for the fourteen-radial sum because its bounded exterior fixes all offsets to one scale. Paper 69's tree-face sewing uses the same identity normalization, with no extra Gram inverse, and its fixed-colour correlated regulator bound is not a whole-spin pressure estimate. Foss's arXiv-linked 20 December 2026 preprint has an independent two-axis angular bound and six-incidence moment mechanism for its 1->5 complex, not this 24-cell band; the current proof instead supplies the second physical frame average directly on the same B-integrated colour array. No use of a proper-vertex replacement, spin-zero trivial representation, changed edge amplitude, or a fictitious positive signed-radial measure has been made.
