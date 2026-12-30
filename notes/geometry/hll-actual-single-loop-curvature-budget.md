[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A sharp single-contractible-loop obstruction to ordinary fixed-Planck smooth curvature, even with only tight total area in probability

This sharpens the earlier full-region [bare Wilson Haar obstruction](hll-actual-fixed-geometry-budgets.md) at fixed physical Planck area. It is a one-contour result. Even without a positive density of loop translates, independence, regular spin moments, or a finite **mean** area assumption, ordinary smooth-curvature holonomy concentration at scale h² on one shrinking simple physical contour forces the entire averaged transverse area to diverge with a fixed positive probability. The cost scale is optimal: an actual gauge-invariant Peter–Weyl loop state realizes it, and is an exact zero mode of the distinct original positive HLL clocks on its own planar contour. This is a physically useful sharp absolute-scale criterion, not a denial of derived/dressed curvature observables or a new general LQG no-go.

## 1. One-edge unitary change of Haar variables preserves the exact local spin measurement

Fix microscopic nonzero ℏ and β, and the true normalized Haar Hilbert of the finite periodic cubic material graph with side N. The ordinary single-edge area has positive physical prefactor a_0>0 multiplying √[j_e(j_e+1)]. Let L be any chosen simple resolved physical loop (uses each traversed edge once). Its actual multiplication holonomy U_L is the ordered product with the correct orientations. Give SU(2) its standard bi-invariant metric, with conjugacy angle θ∈[0,π], identity θ=0. Define B_ε={θ(U)<ε}. This is a true bounded gauge-invariant loop effect, not an inferred classical curvature observable.

For **each** e∈L separately, holding all other holonomies fixed, write
    U_L=A(h_{≠e}) h_e^σ B(h_{≠e}),  σ=±1.
The change of Haar variables from h_e to U_L is measure preserving (left/right translations and possible inversion). On the full unreduced Hilbert space it is an exact unitary identification with one L²(SU(2)) loop coordinate tensored with the other edge and matter factors. The local e Casimir and its spin spectral projection are carried to the ordinary bi-invariant SU(2) loop-coordinate Casimir/its spectral projection: for each fixed set of the other coordinates these maps are bi-invariant isometries. This statement is made for the local e angular derivative with the other coordinates held fixed, so no derivative of the A,B functions with respect to other physical edges is being interchanged. Restricting to physical Gauss states does not alter a norm inequality on this full space. Arbitrary entanglement with other edges, invariant tensors and scalar factors is allowed. The coordinate identifications for different e need not be the same or commute; we will use each only to prove one marginal inequality before collecting the commuting physical spin measurements.

Let P_(e,M) be the true spin cutoff 2j_e+1≤M. In the corresponding one loop coordinate, the finite-rank Peter–Weyl projection's diagonal kernel is the constant
    D_M=Σ_(d=1)^M d² ≤ M³
using actual normalized matrix coefficients and Haar. The Haar measure of B_ε is
    μ(B_ε)=(2/π)∫_0^ε sin²θ dθ ≤ C_H ε³ .
The positive finite matrix P_M 1_(B_ε) P_M has trace μ(B_ε)D_M, so its operator norm is at most this trace. Tensoring with the other Hilbert factors preserves the norm. Consequently on the actual full geometry, for every traversed e,
    ||1_(U_L∈B_ε) P_(e,M)|| ≤ sqrt(C_H ε³ M³).
This is a one-edge spectral uncertainty bound with no factor for the loop length. It uses the genuine ordered Wilson multiplication, exact local spin Casimir, and exact Haar unitaries; a state correlation cannot alter it.

## 2. Whole-area probability cost, not merely an expectation obstruction

Suppose a normalized actual physical state Ψ (or any normal mixed state, by purification with an unaffected reference) has probability at least p_* >0 of U_L∈B_ε. Choose a fixed c(p_*)>0 such that C_H c³≤p_*/4, and for sufficiently small ε take M=floor(c/ε), so M≥c/(2ε). For every traversed edge the previous norm bound gives
    sqrt(p_*) ≤ ||1_B Ψ||
              ≤ sqrt(p_*)/2 + ||(1−P_(e,M))Ψ|| .
Hence the actual marginal probability of spin dimension >M is at least p_*/4 **on every edge of that contour**. This is stronger than merely requiring its original spin to be nonzero. In particular for sufficiently small ε those high-spin edge readouts have j_e≥c/(8ε).

Let n_L be the number of its fine edges and define the genuine bounded observable
    X=(1/n_L)Σ_(e∈L) (1−P_(e,M)).
These are commuting actual spin projections regardless of the chosen state, so X is ordinary bounded count fraction with spectrum in [0,1] and expectation ≥p_*/4. It follows
    Pr(X≥p_*/8) ≥ p_*/8
(using E[X]≤p_*/8+Pr(X≥p_*/8); stronger constants are unnecessary). On this same physical area-reading event at least p_*/8 of the contour edges have the stated large spin. The **actual total** averaged transverse area observable Abar_N=(1/N)Σ_e a_0√[j_e(j_e+1)] includes those nonnegative terms, hence
    Pr[ Abar_N ≥ (a_0 c p_*/64) (n_L/N)/ε ] ≥ p_*/8 .
All statements hold for the actual one scalar loop probability and the actual joint edge-area measurement on identical preparations. No simultaneous sharp measurement of the noncommuting loop and area operators is assumed. This is a whole-area lower-tail probability bound independent of any high-spin moment regularity or even of membership in an unbounded area form domain.

Take a family of resolved material square contours of side h→0, with N→∞ sufficiently that the physical fine paths have the correct perimeter, n_L/N=4h (or comparable constants in a compact regular physical chart). To recover a classical smooth curvature connection in the usual bare-holonomy sense one needs its loop near the identity with angle O(h²): for a bounded smooth connection its classical small-square holonomy is I+O(h²); convergence of the quantum holonomy to its smooth curvature expansion would in particular give probability bounded below, indeed tending to one, of an identity ball of radius ε≤C h². Then the inequality above gives
    Pr[Abar_N ≥ c' a_0/h] ≥ c''>0,
with constants fixed along the sequence. Since a_0 is the fixed physical Planck area coefficient, this contradicts **tightness in probability** of the whole ordinary averaged area, even if only one resolving small loop is used. A mean-area assumption, translated average or tameness of high-spin words is not needed. An event with rare arbitrarily high spin cannot hide the cost here: the area divergence has fixed positive probability. The statement is an ordinary absolute geometric uncertainty obstruction, independent of any choice of actual time evolution. It therefore applies at every selected physical time of a purported ordinary smooth geometry history if that history is required to have tightly bounded whole area at that time.

In a joint varying-ℏ sequence the bound is proportional to a_0 n_L/(N ε). Thus bounded whole area in probability with classical angle ε~h² at the very least needs a_0=O(h) in these fixed coordinate/curvature units (a stronger accuracy ε=o(h²) tightens this condition). This is only a necessary single-loop global-area budget, not sufficient to attain simultaneous local-triad/Wilson curvature concentration; the earlier local metric/flux curvature conditions can be stricter.

## 3. Constructive sharpness with an actual physical loop state

The divergence scale above is not due to an excessively loose use of mixed-state uncertainty. For each actual simple loop take the normalized gauge-invariant central finite-Peter–Weyl wavefunction
    Ψ_M(U_L)=S_M^(-1/2) Σ_(d=1)^M d χ_((d−1)/2)(U_L),
    S_M=Σ_(d=1)^M d².
It is a genuine normalized physical cylindrical state on the entire loop, by true Haar product of its distinct link holonomies and ordinary SU(2) character orthogonality. It is not a coherent state assigned to one vertex. In every component its traversed edges have common j=(d−1)/2, and its actual invariant at each bivalent join is the normalized cup. All other edges can be the ordinary vacuum. Consequently in every supported configuration
    Abar_N ≤ a_0 M (n_L/N)
exactly up to the harmless √[j(j+1)]≤M bound. There is no high-spin tail beyond that cap. In particular the worst-case physical area and its expectation have the same O(M length) upper scale.

For the loop angle θ the actual radial probability density of this state is
    (2/π) |Σ_(d=1)^M d sin(d θ)|² / S_M.
Use the exact finite geometric derivative sum
    Σ_(d=1)^M d z^d =
       ( z (1−z^M)/(1−z)² ) − M z^(M+1)/(1−z)
for z=e^(iθ)≠1. For 0<θ≤π, |1−z|≥2θ/π. Therefore the sine sum is bounded by C(M/θ+1/θ²). Since S_M≥M³/3, its genuine probability tail outside B_ε satisfies
    Pr_(Ψ_M)(θ≥ε) ≤ C'[1/(M ε)+1/(M³ ε³)]
by integrating the squared bound over [ε,π]. For any prescribed p_*<1 choose a fixed sufficiently large K(p_*) and M=ceil(K/ε); then the identity-ball probability is ≥p_* while its actual area is ≤C_*(a_0 length/ε), matching the necessary scaling above up to constants. These are finite physical spin superpositions, not delta distributions or copies of a protected external state.

On a planar rectilinear shrinking contour, each occupied site for each component has a whole missing spatial axis. The exact **original positive HLL Gaussian/Brown clock** rightmost-forward annihilation (previous positive macrogeometry work, including the fixed cosmological volume term if desired) therefore kills the entire finite superposition on its own, locally and globally. The concentrated true bare loop distribution persists exactly under that original positive unitary. To combine it with nonzero genuine dynamics, one may retain any of the previous separated fixed local positive-clock anchors: the loop still contributes no active local root on the prepared input and its bounded measurement is stable for the same fixed short time by the actual whole-generator norm bound. This additional optional preparation is not a new smooth continuum solution. At fixed microscopic Planck area the price for ε~h² is precisely the divergent absolute area found above; taking ε~h instead keeps the actual area O(1), but does not have curvature-sensitive angular accuracy on a square of area h².

## 4. What this does and does not settle

The obstruction is kinematical and absolute, and applies to all of the original HLL variants if their intended fixed-size, fixed-Planck continuum construction demands both a tightly bounded genuine area observable and ordinary bare near-identity loop holonomy at even ONE test shrinking square. The earlier averaged Haar theorem and the new selected-loop result are complementary: the old result ruled out broad spatial families even at a fixed contour size, while this quantitative result identifies the angular-accuracy cost at a single shrinking contour, with no spin-tail regularity assumption.

It does not prohibit using a coarse, relational, deconvolved or renormalized curvature measurement whose relation to the physical edge holonomies is more subtle than ordinary sharp near-identity concentration. It also does not rule out a broad underlying quantum holonomy distribution with a tiny non-Haar statistical signal used to estimate a curvature expectation over many independent preparations. Those are distinct operational tasks; no such dressed dictionary has been constructed in this packet. In the existing fixed physical size joint semiclassical GR histories the area scale shrinks with ℏ, and a choice compatible with this necessary uncertainty hierarchy is available. In the fixed-Planck growing-physical-size homothety the relative classical curvature is instead probed at larger absolute physical cells. The exact positive-clock stationary example above demonstrates the optimal individual angular-resolution cost and why neither arbitrary correlations, nor retaining only a finite number of macroscopic loop probes, suffices to claim a densely resolving ordinary smooth curvature geometry for fixed finite area.

Verification: Lean checks the squared-dimension/length and finite-count arithmetic ingredients. The Haar-coordinate Casimir invariance, exact Hilbert-space projection estimate, actual commuting area-event lower probability and explicit central-character sharp family are analytical. The missing-axis positive-root stationarity uses the original controlled forward source identity, not the different signed model's adjoint vacuum behavior.
