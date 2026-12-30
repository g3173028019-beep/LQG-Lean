[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full original reflected matched EPRL pressure from the mixed-side all-color route

For the original Lorentzian EPRL 24-flag physical band on the nominal curved matched/reflected h-family, with the same normalized linear closed-face factors, ordinary compact identity sewing and fixed finite real gamma, we prove genuine full finite-high-spin norm tightness and the full leading pressure coefficient. The actual normalized positive transfer is Z_J Phi_J with Z_J asymp J^48, and the charged cofinal compact operator \widehat T is the one already constructed and identified on positive-power windows in rerooted-full-charge-pressure.md. Then
\[
           \lim_{J\to\infty} Z_J\|\Phi_J\|
                         =\|\widehat T\|=p_{\rm off}>0 .       \tag{1}
\]
In fact, for every sufficiently small fixed lambda>0, the norm of the original operator minus its complete charge-inclusive low ordinary compression P_{J,J^\lambda}Phi_J P_{J,J^\lambda}, multiplied by Z_J, tends to zero at a strictly negative power of J up to logarithms. Combined with the previously verified stable embedding and comparison of that compression to \widehat T, this gives full operator-norm convergence with the stable charged label identification. The conclusion is on the actual specified growing matched/reflected family, not every possible exterior geometry, and not a claim that LQG's other dynamical problems or physical continuum time limit are solved.

The new estimate handles arbitrary input and output ordinary spins, all fourteen independent radial spins, arbitrary multiple matched-colour collapse and every original Lorentz normal. It improves the all-color Green-frame proof not by introducing a geometric condition but by using its three physically valid side roles on the original mixed 2|3 tensor frontier. The analytic ingredients of all-color-green-frame-pressure.md, including the independent audit of the positive Green frame, are retained literally.

## 1. The complete mixed tag and color layout

At one flag we keep the cap labels A(input), B(output), and the three actual side tetrahedra i=1,2,3 with incoming m_i, outgoing n_i, and the two incident radial labels. The actual radial triangle has edge r_i opposite side i. The fixed h on A--B is the genuine conserved equator dimension. First suppose the tag at A and exactly one side i are on the INPUT side of the local tensor operator, with B and the two other side tags on the OUTPUT. This is the physical 2|3 partition in the existing inversion-order global frontier. Unlike the older all-tag magnetic flattening, we include the true color registers directly in each input/output Hilbert space.

At fixed colors m_j,m_k (the other two side colors of the input cap), and n_i (the unique input side's outgoing color), the actual source label m_i and both the source tag and side-i tag may vary jointly. The physical controls just fixed are orthogonal labels crossing this local input/output partition, so after the estimate their restoration is the supremum over orthogonal blocks. In particular:

* For side i, its m_i label is recorded in its input tag and the source cap; its n_i label crosses into B's output. Thus m_i is an actual variable INPUT color, n_i is a controlled color.
* For each output side j,k, its m label crosses from A and its n label is in both the side output and B output. Its m is a controlled value, n an actual variable OUTPUT color.
* All physical repeated color labels within the same side of the partition are duplicated by an isometric diagonal copy of that discrete register. On the input side its adjoint is the actual equality projection. They do not create independent spin sums.

For every fixed unit open magnetic vector u in V_h, the source cap embedding
\[
  (m_i,\alpha_A,\alpha_i)\ \longmapsto\
            I^A_{\mathbf m,\alpha_A}u \otimes \vert\alpha_i\rangle
\]
is an isometry from the complete source array into the appropriate direct sum of magnetic tensor products with the real side-i tag labels, at these fixed m_j,m_k,n_i controls. This follows because distinct m_i values give orthogonal summands, distinct normalized cap intertwiner multiplicities have orthogonal isometric ranges at fixed color tuple, and the separate side-i tag is a retained orthogonal input register. The same statement holds for arbitrary entangled coefficients on these input indices. There is no factor for counting m_i or either input tag. At target B, for any fixed unit magnetic v in V_h, the complete n_j,n_k, target-tag and ordinary output side-tag projections are again orthogonal by the corresponding cap CG isometries and actual direct-sum label layout. The two true normalized cap invariant factors are 1/sqrt(d_h), as in the earlier all-output source result.

This is the precise extra isometry that permits reversing the role of one side tag. It is not correct to reverse a tag while still treating both m_i and n_i as fixed colors and then independently count its variable source colors. The explicit above input/output array is required.

## 2. All three genuine radial roles for the unique input side

For any radial triangle source-middle-sink order (a,b,c) of the three actual side sites, use the exact same integrated source, middle, sink maps in all-color-green-frame-pressure, with Green-weight positive frame (1), ordinary compact partial trace (2)-(3), and actual direct-sum CG magnetic rows. Write log variables now as h,m_i,n_i,r_i. The ordinary all-output side log gains are

\[
 S_i=\tfrac12(m_i+\max(r_j,r_k)),\quad
 M_{j;\,i\to k}=\tfrac12(r_k+r_i),\quad
 E_i=n_i+\tfrac12\max(m_i,r_j,r_k).
\]
Here S emits both radial carriers, M consumes r_k and emits r_i along the genuine order, and E consumes both radial carriers. The middle row retains the explicit e^{-(1-2delta)d(A,B)} spatial weight, which is indispensable for restoring the full B normal after tracing the h edge. Every row is a **complete** operator for its varying n/output tags with its actual fixed incoming m, not an independent spin-label sum.

When one actual side i is INPUT, its output-tag map is replaced by its real magnetic adjoint in the other cap direction. Reverse the ordinary map, exchange m,n and the directions of the radial wires, and use the actual principal-series dual identifications. Every one of these three possibilities is legitimate:

* If the unique input side is the radial SOURCE, use the adjoint of the ordinary sink with m,n exchanged. It receives m_i and its full recorded input side tag (including varying m_i, controlled n_i), emits n_i and both radial carriers. The log gain is m_i+max(n_i,r_j,r_k)/2, with no tag or m_i count. This follows from the same exact direct-sum CG decomposition of V_{n_i} tensor both radial irreps into all admissible m_i,alpha_i used by the forward sink, followed by adjoint.
* If the input side is the radial MIDDLE, use the adjoint of the ordinary middle with radial in/out exchanged and m,n exchanged. Its gain remains (r_in+r_out)/2 and its same explicit AB spatial decay is retained. The exact direct-sum squared row sum on the common intermediate irrep is <=I as before.
* If the input side is the radial SINK, use the adjoint of the ordinary source with m,n exchanged. Its log gain is (n_i+max(r_j,r_k))/2; it consumes both radial carriers and its actual input tag, emits n_i. This is precisely the Green-frame projected compact partial-trace row (4) in the reverse cap direction, with its appropriate variable m_i bins and harmonic difference count already fused.

When both other sides are outputs, use their ordinary appropriate S,M,E rows. At fixed root A and B normal, take the true three-side acyclic radial triangle contraction by composing these three maps in their chosen radial order; if the unique input side is not first, its independent external side-tag inputs simply remain spectator Hilbert slots until that vertex. All three true radial principal-carrier identities are consumed exactly once, and all outgoing side tags and colors are retained. Nothing changes the external physical direction of side i in the global tag frontier. This is simply another allowed order of the **internal** radial contraction.

For the resulting complete three-side magnetic operator, the direct AB h carrier is inserted by its real SVD. For each singular magnetic pair u,v, the source and target cap identifications of §1 are contractions of norm one on the complete arrays. Including their two normalized factors gives the local operator bound h_dimension^-1 ||T_h(A,B)||_1 times the product of the three side norms. Keeping the middle row's decay, integration of the original B normal is exactly the previous Green-frame proof: the real direct trace bound is C/sinh²(r/2) for positive h, with the spherical channel at spin zero, locally integrable and with its large-r decay supplying the other hyperbolic degree. The severe ball only costs an arbitrarily small D power and the original K5 ten-spherical-function tail restores all four group integrations including on arbitrary color/tag arrays. The small power can be made as small as desired by choosing the complementary frame weight after the tail-cut coefficient; no power depends on a physical cutoff.

Thus denote by D_i^A the best of the following true mixed local gains, with distinct a,b,c any permutation of the three sides and maxima chosen from their actual labels. These are precisely the three roles of the unique input side:

\[
\begin{aligned}
D_a^A &\ge h+m_a+\tfrac12\max(n_a,r_b,r_c)+\tfrac12(r_c+r_a)
                   +n_c+\tfrac12\max(m_c,r_a,r_b),\\
D_b^A &\ge h+\tfrac12(m_a+\max(r_b,r_c))+\tfrac12(r_c+r_a)
                   +n_c+\tfrac12\max(m_c,r_a,r_b),\\
D_c^A &\ge h+\tfrac12(m_a+\max(r_b,r_c))+\tfrac12(r_c+r_a)
                   +\tfrac12(n_c+\max(r_a,r_b)).
\end{aligned} \tag{2}
\]
The middle case is not to be omitted. In particular the two-ordinary-high/cold-extreme/hot-middle configuration becomes strictly suppressing rather than a false critical competitor. Every maximum in these lower gain formulas can be replaced by any of its true terms to give linear inequalities. The reversed physical frontier with B and side i on the smaller side gives D_i^B by exchanging m,n. At the two end partitions with no side on the cap's smaller side, the actual all-output/all-input map of all-color-green-frame-pressure gives respectively
\[
 F_A\ge h+\tfrac12(m_a+\max(r_b,r_c))+\tfrac12(r_c+r_a)
                    +n_c+\tfrac12\max(m_c,r_a,r_b),
 \tag{3}
\]
or F_B by m,n exchange, again for every permutation. No bending of a large side tag or color is used in (2)-(3).

## 3. Entire true graph operator, without exterior independent count

Use the ordinary 24 translated inversion orders of the physical flag graph exactly as in full-macro-area-window-operator-bound.md and difference-shell-pressure.md. They are acyclic orders of the same original 24 flags, not changes of triangulation. Every nonend flag has the smaller side of its local tag split containing the relevant cap and exactly one physical side. At each end it contains just the cap. In the translated orders, the true ranks of the selected small-side incidence occur 6,10,6 times, and the two end occurrences are the actual F_A,F_B. The exact inversion parity reversal balances the A/B directions, giving average gain
\[
 G=\left[3(D_1^A+D_1^B)+5(D_2^A+D_2^B)+3(D_3^A+D_3^B)
                              +F_A+F_B\right]/24 .
 \tag{4}
\]
In each order choose the best actual internal radial triangle orientation for the local mixed map (2) independently of all other flags; this is a local tensor contraction choice, not an orientation change of any interflag physical side tag.

For the fixed fourteen physical radial tuple, externally copy each actual source edge color to the A cap register of its two incident flags. This is an isometry into the tensor product direct sum. Orient every physical shared side wire along the chosen acyclic flag order. Each side wire carries its actual m and n label pair and its original invariant tag. At its later incident flag project the incoming m and/or n controls onto exact equality with the cap copy of that color. For an output side its m crossing from the source cap is a controlled orthogonal label; for an input side its n crossing to the target cap is a controlled orthogonal label, exactly as in §1. The two copies of a same-side color are implemented by the diagonal isometry or its adjoint. At the final output merge the two physical target color copies by the adjoint isometry. These projections, copies, reshufflings and original compact tag identities have norm at most one and exact matrix entries for the original physical shared labels. They do not insert a color measurement in an intermediate band. Different m or n labels are never independently summed for the two occurrences of one physical edge.

The actual full operator at fixed radial history is therefore a sequence of the genuine mixed or end local maps tensored with identities on its unaffected frontier slots, just as in the previous full-tag contraction, but now carried out on the entire physical color-tag direct sums. In particular it controls arbitrary entanglement across the source caps, not only product input colors or tag states. All caps' shape ranks and colors have been included through the orthogonal maps, so the original row/column exterior independent color count is not needed at all. Choosing the 24 equally valid orders and geometrically averaging their norm bounds gives (4) on the same full original operator.

Now partition the physical spin dims into dyadic color/radial shells; the maps use source/target color boxes, with their actual controlled-label values. More restrictive physical polygons in a shell may only reduce allowed input/output components; at fixed controlled source labels an outgoing shell is an orthogonal projection, including strict difference bins if used. Sum the original independently signed radial histories after their finite tag contractions, by triangle inequality. The independent radial labels retain their true count and weight: each r has one dimension weight and its own shell count. Each extreme rank occurs in six local flags and the middle rank in four. With all input/output half-face weights distributed over their two true flag incidences, the cost at one flag is precisely
\[
       C=r_1/3+r_2/2+r_3/3+\tfrac14\sum_{i=1}^3(m_i+n_i) .
       \tag{5}
\]
No claim of orthogonal signed radial histories is used. No exterior color multiplicity can be added to (5), since that would count a family already in the local Hilbert direct sums.

## 4. Exact strict local bound, all eighteen-coordinate branch records

The eighteen nonnegative variables are the three radial logs, three m, three n, h, six D_i^{A/B}, and the two F_{A/B}. From the exact linear gains (2)-(3) take every permissible radial role and every term of the displayed maxima. Use the three existing physical radial-order representatives and their actual rank-one/rank-three interchange.

At each of A,B the compact cap polygon requires at least one lateral dimension comparable to or greater than its actual h. At each ordinary side polygon the largest two of (m_i,n_i,r_j,r_k) likewise differ by only a fixed factor. In dimension logs the top two differ by at most an absolute constant. For the clean finite-ledger statement sort all ten local dimension logs, merging consecutive logs within that fixed slack (transitively); changing any by only a fixed additive constant makes each physical polygon's largest two exactly equal. All nineteen or so resulting max/linear gain/cost expressions are Lipschitz under this bounded rounding, so the unrounded logs cost only a fixed factor of the actual norm. A and B each have an admissible branch h<=m_a, h<=n_b for some actual lateral choices. For side i write R=max(r_j,r_k), S=min(r_j,r_k) in the selected radial order. Its actual polygon has one of the two covered cases:
\[
     m_i=n_i\ge R,\qquad \text{or}\qquad m_i,n_i\le R .
\]
In the second case, if R>S, one of m_i,n_i must equal R; therefore in **both** cases the necessary inequality R-S<=m_i+n_i is true. Retaining just that linear inequality rather than further subdivision is already sufficient. Omitting it produces a spurious critical case with a lone large radial at a compact side; such a history is not physically admissible.

Define the nonnegative physical surplus
\[
            Q=\sum_i(r_i+m_i+n_i)-2h .
\]
The complete exact rational certificate proves on all 3 radial-order representatives ×8 side branches ×9 cap branches =216 physical local cases:
\[
                     G-C\ge 2h+Q/96 .       \tag{6}
\]
Here Q>=0 follows already from the two cap polygons. Every coefficient is rational and every Farkas multiplier is nonnegative. The exact companion replay independently reconstructs all 18-coordinate physical role rows, all physical branch inequalities, all 216 rational identities and the no-carry budget; no optimization is invoked in replay. The Lean row table and the three finite 72-record modules check the integer identities with kernel reduction. No polynomial/radial window or chosen scale ratios are required by any inequality. The strict surplus 1/96 is an unoptimized certified constant, not a fitted critical exponent.

## 5. The true global surplus controls every nonnominal exterior scale and radial scale

In the actual 24-flag band put \(h_t=\log_2 d_{h_t}\asymp\log_2 J+O(1)\), and use the unrounded independent dimension logs (the bounded idealization errors cost only constants). Summing Q over the physical incidence gives
\[
 Q_{\rm band}=\sum_{\rm radial\ x}\deg(x)r_x+
        \sum_t\left[q_t(m)+q_t(n)\right],\quad
 q_t(m)=\sum_{e\ni t}m_e-h_t .
 \tag{7}
\]
Each radial has degree four or six. For each cap the largest actual slice dimension B_t satisfies B_t>=d_{h_t}/3 (up to the harmless dimension convention), so \(q_t(m)+C_0\ge0\) for a uniform C_0. It dominates both the log of its second-largest lateral dimension and its positive largest-lateral excess log(B_t/J)_+, after increasing the constant depending only on h-family ratios. The same holds for q_t(n).

The crucial nonnominal exterior anchoring uses the exact genuine equal-area graph, not a norm estimate assuming the matching in advance. The reference curved h-family has exactly the sixteen equal-area adjacencies and twenty strictly separated ones; its equality graph is four paths of length three plus four single edges. This is the actual physical census already verified in finite-j-small-radial-complement.md. Such a graph has one and only one perfect matching, precisely the nominal twelve rank1--rank3 edges. All unequal adjacent conserved dimensions differ by >=c_sep J for large J with the actual rounding. These facts hold directly for the specified nominal reflected h, without requiring geometric shape assumptions on the current exterior state.

For a single source cap color list let L_m be its largest of the 24 ordinary nonnominal dimensions (not its 12 nominal matched dimensions). If every flag's second-largest dimension M_t is less than eta J, choose eta below \(c_h/6,c_{\rm sep}/8\), with c_h J a lower bound on d_h. Each flag has a unique dominant side of dimension >=c_h J/3. Since that physical side is shared at its other endpoint and exceeds eta J, it must be dominant at both endpoints. The selected dominant sides form an actual perfect matching. The cap polygon gives \(|B_t-d_{h_t}|\le2M_t+O(1)\). Thus every selected adjacency joins the two equatorial dimensions differing by at most 4 eta J+O(1); all twenty strictly separated adjacencies are excluded. The unique equality matching forces every selected side to be nominal. Consequently each ordinary nonnominal dimension is a nondominant side, and max M_t>=L_m. If instead some flag's second-largest dimension is >=eta J, then max M_t>=eta J. In all cases
\[
                  \max_t M_t\ge c\min(L_m,J).
\]
It follows from (7), after fixed additive constants, that the sum of cap surplus controls log min(L_m,J). If L_m>J, at an occurrence of the ordinary edge attaining L_m either it is nondominant, giving the whole log L_m in that cap surplus, or it is dominant, giving log(L_m/J). Together with the previous second-largest bound this controls at least (1/2)log L_m up to constants. All cap surpluses can be made nonnegative by adding fixed C_0, so no other cap can spoil this estimate. Repeat for the output list n. The radial positive term in (7) directly controls log R, where R is the largest radial dimension. Thus for a uniform c>0 the actual sum satisfies
\[
        Q_{\rm band}\ge
           c\max\{\log_2 L_m,\log_2 L_n,\log_2 R\}-C_1 .
        \tag{8}
\]
This works for arbitrary input states, including both lists entirely outside the nominal matching sector; it also works if many nominal matched output charges collapse. A small matched charge without high ordinary sides would itself violate its local cap polygon, so no independent matched-charge escape was dropped.

## 6. Full actual shell tail at the matching scale and exact pressure coefficient

Sum (6) over the real 24 flags. The leading gain \(2\sum_t h_t=48\log_2 J+O(1)\) is precisely the inverse exponent of the known normalization \(Z_J\asymp J^{48}\). Any ordinary/radial dimensions in a given box are at most \(C(J+L_m+L_n+R)\): for the other nominal matched side colors use their actual cap polygon and the two ordinary lateral dimensions. The cutoff and weak-frame estimates incurred only an arbitrarily small fixed power of this maximum dimension (as well as fixed log powers). Set \(s=\max(\log_2 L_m,\log_2 L_n,\log_2 R)\). In the normalized operator norm the true shell bound is therefore
\[
       C_\delta J^\delta 2^{-(c/96-\delta)s}
                         (1+\log_2 J+s)^B
\]
for arbitrary small fixed delta>0, after reducing c/96 if necessary and absorbing all constant rounding factors. At most polynomially many dyadic shell tuples fit at each s (fixed 36+36+14 independent log variables). All color multiplicities have already been handled by the actual local direct sum maps; the fourteen radial face counts and weights are in (5). Thus the bound is summable in the genuine radial/exterior shell indices, not an assumption about cancellations among spin histories.

For any fixed positive lambda, the complement in which at least one of L_m,L_n,R exceeds \(J^\lambda\) has s>=lambda log_2 J-O(1). Choose delta sufficiently small compared with lambda and c/96. The sum of the actual normalized omitted-shell norm bounds is \(O(J^{-\eta_\lambda}\operatorname{polylog}J)\) for some \(\eta_\lambda>0\). The original severe group tails were made arbitrarily smaller, before this dyadic sum. This establishes full uniform finite-J pressure tightness at an arbitrarily small positive power, including high-input/high-output corners and simultaneous radial and matched-charge collapse.

In particular take the sufficiently small lambda admitted by the already established power-window-finite-matching-comparison / rerooted-full-charge-pressure. Put \(L=\lfloor J^\lambda\rfloor\) and keep the *actual* exterior projection \(P_{J,L}\) onto all ordinary dimensions <=L, with all allowed matched offsets and all actual shape tags. Then
\[
 \| Z_J(\Phi_J-P_{J,L}\Phi_JP_{J,L})\| \longrightarrow 0 .
\]
That follows from the actual omitted high input or output norm-tail, without any spectral positivity argument or assumption about the would-be principal input. The CP17 comparison proved separately that the full all-radial compressed normalized original operator, under its stable physical charged cap embeddings, converges in norm to the full all-offset compact cofinal \(\widehat T\). Combining the two norm statements proves (1), not just a lower bound on the full pressure or convergence for prepared tight sources. Equivalently the complete normalized original operators differ by vanishing operator norm from their stable identified cofinal compressions; using the same low-sector label identification and extending by zero when necessary gives the asserted common norm limit. The positive original matched-family spectral end, already established by true mirror CP and self-adjointness, therefore has its leading coefficient p_off, not a competing macroscopic high-input Perron normalization. No simplicity of the limiting principal eigenspace is required.

**Verification and scope.** Analytic proof uses the true normalized SU(2) direct-sum isometries and their physical source/target color arrays, actual magnetic dualities, actual positive Green and weak spherical frames (previous independent audits), exact source-middle-sink operators and their adjoints, the original acyclic flag frontier/same-color identities, and the proved unique physical equality matching. The finite certificates check every new strict local coefficient identity without numerical optimization at replay time. This is the full unrestricted spin/radial/normal pressure coefficient of the specified actual nominal curved matched/reflected original band; it neither adds geometric closure to the EPRL model nor proves an arbitrary-family principal pressure, exact continuum GR dynamics, or a uniform spectral gap.
