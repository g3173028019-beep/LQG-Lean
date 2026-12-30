[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual nonzero proper-time escape from ALL bounded graph depths with nondegenerate physical geometry

The earlier exact finite-proper-time spectral dispersion theorem proved vanishing average weight of every uniformly fixed-rank physical probe. It expressly left out the projector onto all graph states of depth <=d, since the angular dimension of that projector grows with the ordinary spin k. The fixed-beta finite-proper-time metric theorem supplied genuine nondegenerate grouped geometry but only an upper bound on growing graph depth. We now connect these: on the actual regular bare and positive dust-band physical states, for every fixed integer d and every fixed bounded interval of original nonzero proper-time sampling, the probability of at most d genuine inserted loops tends to zero, **including all available old angular states**. The true grouped metric simultaneously concentrates at the fixed nondegenerate shape. The result is convergence in actual clock-time measure, not pointwise escape at every time.

The key new estimate is a uniform weighted bound on the actual Gauss projector (before physical normalization). It prevents the k^(3/4) loss of the previous gauge-projected moment estimate and permits a fixed-rank approximation to the entire bounded-depth physical subspace on these evolved packets.

## 1. Gauge-equivariant comparison before imposing the old local Gauss constraint

Use the original selected rigid nonfundamental integer-color four-ray physical graph and true spin-two ALM old-germ source. Choose regular four original spin-k coherent directions n_i, i=1,...,4, satisfying sum_i n_i=0 and a nonzero oriented triple, with all eligible old-old pair angles strictly inside (-1,1). Beta is fixed finite and nonzero. The normalized old tensor highest-weight state is u_k, and P_G is the actual SU(2) Haar projection at the old vertex. The prior nondegenerate coherent closure estimate supplies
    ||P_G u_k|| >= c k^(-3/4), c>0,
for this fixed closed shape at large k. Its normalized projection is the genuine bare physical vector psi_k. Other old vertices, if included, use the same actual commuting-factor physical realization as before. One selected local source factor suffices for the following graph-occupation bound.

On the finite graph-depth R_k=floor(k^b), 1/2<b<2/3, use exactly the gauge-invariant smooth comparison generator D^sm_k of alm-dust-fixed-beta-actual-proper-time-metric-concentration.md:
    D^sm_k = d_beta sqrt(k) w_sm(Q_tot,k) (B/k²)^(R,sm) w_sm(Q_tot,k).
It keeps the genuine source intertwiners and graph transitions, smooths only the regular inverse-root/old-angle functions, and is a bounded self-adjoint comparison as before. Define the same gauge-invariant expression before Gauss projection, on the finite-cut full old magnetic tensor times the finite history loop-index spaces. The use of the three-total-ray cubic as the inverse-volume argument is a gauge-invariant comparison extension; it equals the specified physical AL cubic on the original Gauss-invariant subspace, by exact total ray closure. No claim is made that this extension is the AL volume on noninvariant states. The actual source and its angular matrices are equivariant before local Gauss projection. History orbit normalization or any remaining permutation symmetry is implemented by contractions/projectors on the loop-index history spaces, and the rigid old anchors remain fixed. This allows the pre-projection tensor notation without introducing distinct physical labels absent in the rigid graph chart.

Let zeta_k(t)=exp(-it D^sm_k) u_k. Gauge invariance gives the physical comparison trajectory
    xi_k(t) = P_G zeta_k(t)/||P_G u_k||.
On the physical subspace this is precisely the previous comparison, and the genuine full original dust evolution satisfies
    sup_|t|<=T ||U_D,k(t) psi_k - xi_k(t)|| -> 0              (1)
for every fixed real proper-time T. The earlier proof uses the original bounded positive volume gap, smoothing replacement on the polarized state, growing-depth Schur and Dyson boundary estimates, and actual self-adjoint realization; nothing in (1) is replaced by a trajectory of an unprojected physical theory.

For the unprojected comparison set F_i=J_i/k and Y_(i,a)=F_i^a-n_i^a. The normalized source D^sm_k/sqrt(k) has all fixed old-coordinate commutator seminorms uniformly bounded on the growing cut. This was proved from the genuine old-old/mixed/new pair action and the smoothed volume; it is an operator estimate on the magnetic tensor spaces before projecting, not a gauge-projected vector bound. Old-coordinate commutators themselves gain 1/k from the exact normalized magnetic algebra, hence
    [D^sm_k,Y_(i,a)] = O(k^(-1/2))
with uniformly bounded smooth coefficients. For the bare unprojected product u_k every fixed centered magnetic word of length m has norm O_m(k^(-m/2)), directly by the spin highest-weight ladder bounds. Evolving the word, differentiating each factor, and moving the resulting smooth coefficient to the left loses one centered factor with k^(-1/2); any extra lost factor from commuting it past another centered coordinate costs another k^(-1). Induction on the word length under the integrated unitary differential identity consequently yields
    sup_|t|<=T ||Y_1 ... Y_m zeta_k(t)|| <= C_(m,T) k^(-m/2). (2)
Unlike the physical projected estimate, (2) has no k^(3/4) prefactor, because its initial data have unit norm before gauge projection. This does not discard any actual physical graph transition in the comparison source.

Let N_i=k-n_i dot J_i be the ordinary old excitation operator about the chosen direction, with eigenvalues m_i=0,...,2k, and N=sum_i N_i. All old spins remain k. The exact SU(2) Casimir identity gives on each spin
    sum_a Y_(i,a)^2 = (2 N_i+1)/k.
Indeed J_i²/k²=1+1/k and n_i²=1. Summing all four legs,
    2N+4 = k sum_(i,a) Y_(i,a)².
Every power of the right side expands as actual ordered old-coordinate words; (2) therefore implies
    sup_|t|<=T ||(1+N)^p zeta_k(t)|| <= C_(p,T)                (3)
for every fixed nonnegative integer p. Thus the pre-Gauss excitation moments are uniformly bounded at finite proper time, even while real loop count may grow. This uses quadratic old-spin deviation, not the false conclusion that a first-order n_i dot F_i fluctuation alone bounds N.

## 2. Actual Gauss projection weighted estimate, uniform in loop count

At the old vertex use the product eigenbasis |m>=tensor_i |k,k-m_i>_(n_i), with M_m=sum_i m_i. It is an orthonormal magnetic basis before Gauss projection. We need a bound on the Haar projection on arbitrary superpositions of these excitations, also allowing arbitrary graph/loop-index factors.

First consider one spin-k representation and any unit direction u. On |k,k-m>_n the centered spin component A=u dot J/k - u dot n satisfies for every fixed positive integer l
    ||A^l |k,k-m>_n|| <= C_l ((m+1)/k)^(l/2) .               (4)
In the n-axis basis a single application of A is tridiagonal. Its diagonal magnitude is at most m/k; off-diagonal magnitudes are bounded by C sqrt((m+1)/k) from the exact spin raising/lowering coefficients. The same bound with m+l+1 holds on all indices reached in l operations, since every application shifts m by at most one. Since 0<=m<=2k, the diagonal term is also bounded by C sqrt((m+1)/k) uniformly (with changed C_l on the finite neighboring indices). Expanding at most 3^l paths proves (4), including m or n near the spin endpoints.

Let g∈SU(2) act on the directions by its adjoint rotation. For two fixed coherent axes n and gn at distance delta=|n-gn|>0, take u=(n-gn)/delta so that their classical component centers differ by delta. Split the spectrum of u dot J/k at the midpoint of those two centers. The norm of the opposite-half component of each state |k,k-m>_n and U(g)|k,k-m'>_n is bounded by (2/delta)^l times the respective centered l-th norm in (4), using the ordinary self-adjoint spectral theorem. Splitting their overlap into these two orthogonal spectral halves gives
    |<k,k-m|_n U(g) |k,k-m'>_n|
       <= min(1,C_l [sqrt((1+m+m')/k)/delta]^l).             (5)
There is no assumption of exact exponential coherent overlap for excited spin states.

Now use the four-spin product. Define
    delta(g)=max_i |n_i-Ad(g)n_i|.
The nondegenerate reference directions have at least two nonparallel directions, so the only SO(3) rotation fixing all four is the identity. Near the identity the infinitesimal map omega -> (omega cross n_i)_i has trivial kernel, equivalently sum_i |omega cross n_i|² is positive definite in omega. By local smoothness/comparability of coordinates, delta(g) is bounded below by c times the distance of g from the two central points ±I in SU(2) near them; away from those points it is bounded below by a fixed positive number by compactness. Haar measure of the set delta(g)<=d is thus at most C d³ for small d, with the fixed three-dimensional group volume. This statement holds for the fixed nondegenerate physical shape independently of k.

Apply the one-spin inequality (5) to the leg attaining delta(g), bounding the other three overlaps by one. For two old multiindices m,m' let a=sqrt((1+M_m+M_m')/k). Using l=4, the absolute product overlap is bounded by min(1,C(a/delta(g))^4). The Haar integral obeys
    integral min(1,C(a/delta(g))^4) dg <= C' a³ .
For a>=a0 this follows from the trivial bound and a fixed larger C'. For small a, the region delta<=a has measure O(a³); the shells 2^j a<delta<=2^(j+1)a carry measure O(2^(3j) a³) and integrand O(2^(-4j)). Their geometric sum is O(a³), including the compact far region. Hence uniformly in every allowed excitation index,
    integral |<m|U_old(g)|m'>| dg
       <= C k^(-3/2) (1+M_m+M_m')^(3/2).                   (6)
This is a polynomially weighted gauge projection estimate, not a claim that high excited states retain the original unexcited overlap.

Write an arbitrary unprojected vector in the entire cut history space as
    zeta=sum_m |m> tensor zeta_m.
The other tensor factor is an arbitrary loop/index/history representation; the unitary action of g on it has norm one. Its matrix elements are bounded by ||zeta_m|| ||zeta_m'||, independently of the number of loops or its dimension. If further graph symmetrization is present, it is a contraction commuting with the gauge action and old excitation operators as stated in section 1. The norm of the actual Haar projector satisfies
    ||P_G zeta||²=<zeta,P_G zeta>
       <= C k^(-3/2) sum_(m,m') ||zeta_m||||zeta_m'||
                         (1+M_m+M_m')^(3/2)
       <= C k^(-3/2) [sum_m (1+M_m)^(3/2)||zeta_m||]² .
For the last step use 1+M_m+M_m' <=(1+M_m)(1+M_m'). In a four-spin tensor the number of multiindices of total M is at most binom(M+3,3), so Cauchy-Schwarz gives
    [sum_m (1+M_m)^(3/2)||zeta_m||]²
       <= [sum_m (1+M_m)^(-5)] [sum_m (1+M_m)^8 ||zeta_m||²]
       <= C ||(1+N)^4 zeta||²,
because the scalar sum is bounded by a convergent constant times sum_M (1+M)^(-2). All finite k index ranges are subsets of this fixed summation. Combining,
    ||P_G zeta|| <= C k^(-3/4) ||(1+N)^4 zeta||.             (7)

Equation (7) gives exactly the same k power as the physical lower normalization of the original coherent state. It is uniform in the finite graph-depth cut, since the loop-index representation entered only through its unitary norm. It holds for arbitrary old excitation tails and arbitrary loop states without asserting that those vectors are physical before projection.

## 3. Physical bounded-depth capture by uniformly finite rank

Fix an ordinary loop depth d, independent of k, and let G_d be the full true graph-sector projection onto at most d surviving source loops, including EVERY angular state therein. We spell out the finite-contact-class point, since a bound on surviving loop number alone would not control arbitrary analytic graph moduli. Work in the same regulated rigid LOCAL source chart of qsd-master-alm-exact-vertex-product-locality.md and qsd-master-alm-retargeted-link-first-jet.md, with the actual original exact maximum+1 endpoint contact prescription and the fixed local untangled loop representatives. We do not enlarge it to independently arbitrary knot, link or jet-modulus classes. At each of the four original tangent rays start with its one ordinary anchored germ. Finite contact orders of analytic germs form their ultrametric jet tree: if contact(l,a)>contact(a,b), then contact(l,b)=contact(a,b), by equality of the lower jets. Inserting a special-loop endpoint at a takes its contact to a exactly one larger than a's current maximum and all other contacts equal to those of a. Thus this operation replaces the leaf a of the existing contact tree by a binary cherry with two leaves (the old anchor and the new endpoint), whose contact level is exactly one above the preceding branch level, using the fixed base order when the ray has a single germ. An inverse admissible source removal collapses such a cherry; the strict contact rule recovers its unique surviving anchor (see alm2015-all-loop-rigging-weighted-volume-bound.md), and the exact maximum+1 condition means the branch levels after collapse are precisely the original ones. The core ordinary germs are never removed. This description remains true if an insertion is anchored on a previously inserted loop germ instead of an original germ; its contact tree is subjected to the same local cherry operation. Consequently repeatedly inserting and deleting does not store arbitrarily large expired contact orders in a bounded-depth graph: each remaining tangent tree has at most its one ordinary anchor plus 2d surviving loop endpoints, so every contact level is at most the fixed base order plus 2d. Pairing the new endpoints into real loops adds only finitely many possibilities. The fixed local representative charts use the allowed smooth graph averaging (preserving analytic representatives); no further independent knot/higher-jet label is introduced by the chosen untangled graph-adapted loop prescription. Deleting loops leaves that local class. Thus the actually generated contact charts, and their finite spin-two loop endpoint tensor dimensions at depth <=d, have a bound independently of k. This argument is essential; if the contact rule only imposed an arbitrary larger order, or if independent tangle/modulus labels were allowed at each insertion, the finite-rank step below would require a new estimate. Equation (10) concerns the full bounded-depth angular sector of this actual regulated local source chart and does not claim escape from arbitrary graph sectors not reached within it.

Let P_M be the preprojection spectral projection of N onto N<=M, M fixed. Both G_d and P_M commute (they select loop/history labels and old magnetic indices separately), and G_d commutes with the actual Gauss projector. P_M need not commute with P_G and we do not assume that it does. Define the physical subspace
    K_(k,d,M)=range(P_G P_M G_d).
It lies inside the true Gauss-projected graph-depth sector and has dimension bounded by C_d binom(M+4,4), independently of k: there are at most that many old excitation multiindices, times the fixed finite total spin-two loop/history dimension. Further projection or averaging cannot increase the dimension. Let Kproj be its physical orthogonal projector.

The relation G_d xi_k(t)=P_G G_d zeta_k(t)/||P_G u_k|| places its part with N<=M in K_(k,d,M). The remaining difference is bounded by
    dist(G_d xi_k(t),K_(k,d,M))
       <= ||P_G (1-P_M) G_d zeta_k(t)||/||P_G u_k||
       <= C ||(1+N)^4 (1-P_M) G_d zeta_k(t)||                (8)
by (7) and the genuine physical normalization lower bound. For any fixed p, the number tail is at most (1+M)^(-p) ||(1+N)^(4+p) zeta_k(t)||. By (3) it is uniformly small:
    sup_|t|<=T dist(G_d xi_k(t),K_(k,d,M))
       <= C_(p,T) (1+M)^(-p).
The physical comparison (1) transfers this estimate to the exact full original dust unitary, with an additional o_k(1) term uniform on the chosen finite proper-time horizon. In particular
    ||G_d U_D,k(t)psi_k||
       <= ||Kproj U_D,k(t)psi_k|| + C_(p,T)(1+M)^(-p)+o_k(1). (9)
This is an approximation to the entire bounded-depth projector on the actual evolved coherent packet; no uniform rank is asserted for G_d itself. The underlying old magnetic dimensions can grow freely.

## 4. Escape at finite actual dust proper-time resolution

Fix a true proper-time interval I of positive length L contained in [-T,T]. The actual spectral dispersion theorem alm-fixed-proper-time-physical-spectral-dispersion.md applied to the unchanged full original U_D,k and psi_k gives its true positive trace-one time-average R_k(I) with ||R_k(I)||->0. The theorem follows from the genuine fixed-spin-scaled source spectral law converging to the atomless contact-word law, and its exact Schur kernel bound on the physical clock average. It does not require comparison with a growing-time graph-word approximation.

For each fixed d,M, Kproj as above has uniformly bounded rank, so
    (1/L) integral_I ||Kproj U_D,k(t)psi_k||² dt
       <= C_d binom(M+4,4) ||R_k(I)|| -> 0.
Taking squared norms in (9), integrating and sending k->infinity first gives
    limsup_k (1/L) integral_I ||G_d U_D,k(t)psi_k||² dt
        <= 2 C_(p,T)² (1+M)^(-2p).
Send M->infinity. Thus
    lim_k (1/L) integral_I Pr_(U_D,k(t)psi_k)[actual loop depth<=d] dt =0.  (10)
Every fixed d and every such interval I are allowed, in particular intervals completely separated from t=0. This is convergence in probability for the original physical state with a uniformly sampled finite proper-time uncertainty. The exceptional set of original times at which depth<=d has instantaneous probability above epsilon has measure tending to zero by Markov's inequality. A summable diagonal subsequence for all integers d and fixed bounded intervals additionally yields almost-everywhere escape along that subsequence. We do not infer pointwise escape at every fixed nonzero t or exclude narrow revival windows. In particular t=0 remains the exact bare state.

By the previous fixed-beta true metric theorem, on those same exact trajectories the normalized grouped AL geometry remains concentrated at the specified nondegenerate shape on every compact proper-time horizon, uniformly in t. The conjunction of that concentration and (10) proves that the genuine loop complexity diverges under finite actual proper-time sampling while the actual grouped AL geometric metric/volume is nondegenerate and sharp. The previous Dyson upper-tail argument still bounds true graph depths above k^(1/2+epsilon) in probability for any fixed epsilon<1/6 (choose its growing depth cutoff between these exponents and transfer the true norm comparison). Thus this is genuinely growing dressing but still sublinear in old flux. It is not a claim of new macroscopic Einstein geometry generated by that dressing.

Strictly positive dust energy can be imposed without losing (10). Pick a compact positive spectral band of the normalized actual signed dust generator with nonzero limiting mass and boundary of zero limiting measure, as in the earlier positive-band theorem. To transfer (9), approximate its normalized true spectral preparation by finite true Fourier pulses of H_D/(hbar sqrt(k)) with coefficients fixed before taking k large, then remove the approximation in actual physical norm. Each pulse is a small original time shift of the bare trajectory, uniformly inside a slightly enlarged fixed proper-time horizon, so uses the EXACT SAME finite-rank subspace K_(k,d,M) and original excitation-tail estimate. For a fixed pulse approximation its coefficient sum is finite, and M can then be chosen large. The actual positive-band normalized spectral laws converge to the corresponding restricted atomless limiting laws, so their exact time-average operator norms also tend to zero. Combining these limits proves (10) on the positive dust physical energy band, while its original conserved positive-energy law and nondegenerate metric/density calibration remain valid.

The scalar clock on a fixed compact strictly positive band admits the same bounded-depth argument on the material-proper-time section variable theta=sqrt(k) Delta phi: its true comparison source is sqrt(k) times a smooth function of the normalized actual pre-root source, as established in alm-scalar-dust-common-finite-proper-clock.md. The unprojected old-coordinate commutator factor is again k^(-1/2). A smooth source filter on the bare product obeys (3), since moving that smooth filter past centered old coordinates costs 1/k per additional lost factor. Gauge equivariance commutes with the filter and the true positive normalization is bounded as k grows. All estimates (7)-(9) then apply with that scalar source and section variable. For a fixed strictly positive band, its actual normalized charge spectral law is atomless in the high-spin limit by the positive square-root pushforward, and the exact physical generator in theta has the diverging scale sqrt(k), so the same Schur averaging proves bounded-depth escape in every fixed theta window. Its actual rest-duration readout lies in the corresponding finite interval of positive lapse-calibrated durations; a broad band has the genuine charge-dependent lapse spread previously proved. This is escape in scalar-section sampling, not a separately proved joint PVM of graph depth and quantum proper duration or pointwise equivalence of the scalar and dust clock theories.

## 5. Verification and boundary

ALMActualClockBoundedDepthEscape.lean kernel-checks the finite weighted Cauchy-Schwarz inequality by an exact sum of determinant squares, old quadratic excitation identity including its four-spin normalization, separation of gauge projection weights, radial fourth-power tail scaling, cancellation of the common gauge normalization scale, weighted excitation-tail estimate, binary-contact-cherry insertion leaf count and maximum contact-height bound at finite current loop count, and the averaged depth probability bound. The uniform SU(2) overlap estimate, Haar small ball, bounded pre-projection excitation moments, finite graph-depth history rank and actual original proper-time spectral dispersion integration are the analytic proof above, relying on the separately established physical sector/source results. The physical normalizations and operators are not modified. This result does not establish global physical Hilbert completeness, essential self-adjointness beyond the adopted true sector realization, a rate of divergence of the typical loop count, fixed-time pointwise escape, or interacting spatial GR propagation.
