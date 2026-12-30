[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An area-budget obstruction for microscopic AL Wilson curvature, even after a true volume pulse

**Question.** The actual quantum cubic Kasner volume-pulse construction first takes η→0 at *fixed* mesh h. What goes wrong if a physical Planck parameter and a refining square are specified together? Here is a state-independent answer, not an estimate for a chosen coherent ansatz.

Let an edge e occur precisely once in a closed SU(2) word on any finite graph; a cubic plaquette is the case of interest. Its fundamental normalized trace is W, and θ=arccos(W) in [0,π]. Use the actual elementary transverse area for one puncture A_e=b η sqrt(j_e(j_e+1)), b=|κγ| with the same chosen flux calibration as the graph note (any fixed nonzero calibration only changes constants). Suppose the *expected unsigned area* is ≤C h² on this single boundary edge. No requirement is imposed on the other edges, entanglement, purity or a Gaussian form. This condition persists after exp(−iλ V̂_AL/η) for any λ since the AL volume preserves every edge Casimir.

1. If a single-preparation normalized curvature readout (1−W)/h⁴ concentrates in probability at any finite nonrandom number, necessarily **η/h⁴→0**. In particular, η≪h² from area quantization alone is not sufficient as a necessary scale hierarchy: microscopic Wilson curvature imposes two additional mesh powers.
2. If η/h⁴→∞, then (1−W)/h⁴→+∞ in probability in every such state; even finite tightness fails. When η is of exact order h⁴, finite concentration is impossible but a nontrivial limiting law is not excluded.
3. If η/h²→∞, in particular at fixed η>0, the unscaled W tends in total variation to its fundamental Haar law (2/π)sqrt(1−w²) dw, not to the classical identity. These three impossibilities are uniform in the volume pulse. They apply to the quantum protocol because exact V̂ preserves Casimirs, not because it can be replaced by a classical shift. They also apply without a pulse.
4. At a single chosen plane and pulse strength the threshold is sharp as an *area-versus-localization tradeoff*: whenever η=o(h⁴) there are explicit pure Gauss singlets with deterministic target curvature readout and mean-square convergence of each boundary-edge area to any prescribed A h² relative scale. They have zero AL volume and are not semiclassical Kasner preparations. No assertion of sufficiency for all the nontrivial volume-pulsed Kasner data follows.

Here h is a dimensionless coordinate grid length with the physical coframe, loop shape, and nonzero reference length used to form dimensionless ratios kept fixed. Equivalently formulate the tests using the physical area budget and target angular scale below. This is a Born-probability resolution criterion; it does not forbid extracting a tiny regularized signal by arbitrarily many independent measurements.

## Distributional reduction on the true graph Hilbert space

On L²(SU(2)^E), change the e-variable to the ordered word holonomy g, retaining all other variables. For fixed other links this is just left/right translation of g_e or its inverse; the Haar measure and bi-invariant e-Casimir are unchanged. Thus W becomes the scalar multiplier tr(g)/2, including on arbitrarily entangled states. A finite mixed state can be purified, so it suffices to treat vector-valued functions of one SU(2) variable with arbitrary spectator Hilbert space; general normal mixed states follow identically. Gauss invariance is harmless since the estimate is on the whole Hilbert space.

Let m=2〈j_e〉≤2〈A_e〉/(bη). Let P_n retain doubled spins k=2j from 0 to n−1. Its scalar integral kernel has constant diagonal D_n=sum_(l=1)^n l²=n(n+1)(2n+1)/6≤n³. This follows by the Schur orthonormal matrix coefficients sqrt(k+1) D^j_ab(g): the sum of their pointwise squared norms in each block is (k+1)² by unitarity. Cauchy–Schwarz for these functions, also with vector-valued coefficients, gives ||1_S P_n ψ||²≤D_n μ(S) for a measurable S in SU(2), with normalized Haar μ. The complementary state has squared norm ≤m/n by spectral Markov. Triangle inequality yields the exact convenient upper bound

    Pr(g in S) ≤ (sqrt(D_n μ(S))+sqrt(m/n))²
                ≤ 2 n³ μ(S)+2m/n.                             (1)

No distributional semiclassical approximation enters (1). The radial Haar density is (2/π)sin² θ dθ. A shell |θ/h²−t|≤δ for fixed t≥0 and 0<δ≤1 has volume ≤C_t δ h⁶ (at t=0 the bound improves to C δ³ h⁶). A ball θ≤T h² has volume O_T(h⁶).

If (1−W)/h⁴ converges in probability to a finite constant, then θ/h² converges in probability to its finite square-root rescaling because 1−cos θ~θ²/2 with θ→0. If m h² were bounded by M along any subsequence, choose n=ceil(B/h²). In (1) the upper bound on every fixed narrow shell has limsup ≤2 C_t B³ δ+2 M/B. First make B large then δ small: the probability cannot tend to one. Thus h²m→∞ is mandatory, forcing η/h⁴→0 under the area bound. Equivalently, for a general target angular scale d and area budget A, finite deterministic concentration of θ/d requires d〈j〉→∞ and hence bη/(A d)→0 when both the aperture and d tend to zero. Unlike a Robertson estimate, the result holds also where the first derivative of the normalized trace vanishes.

If η/h⁴→∞ then h²m→0. Choose n=ceil(sqrt((1+m)/h²)), so h²n→0 and m/n→0. For θ≤T h² both terms in (1) vanish; this proves divergence in probability of the normalized readout, not merely failure of a mean. The estimates invoke only the conserved spectral budget and hence allow different λ at every h.

Finally, if η/h²→∞, the exact gap bη sqrt(3)/2 gives p=Pr(j_e>0)≤2〈A_e〉/(sqrt(3)bη)→0. Condition a purification onto j_e=0. Its trace distance from the original state is sqrt(p), by the pure-state overlap sqrt(1−p). In the conditioned state this edge is the constant Haar wavefunction, independent of every other edge and spectator. The word therefore has Haar law exactly, and the W distance in total variation is ≤sqrt(p). Its limiting mean is zero and variance is 1/4.

## Sharp one-loop Gauss-singlet benchmark

For η=o(h⁴), fix target t>0 for θ/h², area coefficient A>0, δ_h=sqrt(η), and p_h=2A h²/(bη). Thus δ_h=o(h²), p_h δ_h→∞. A class function of the complete plaquette holonomy is exactly invariant under all vertex gauge actions. Set its Weyl radial wavefunction

    u_h(θ)=δ_h^(-1/2) φ((θ−t h²)/δ_h) exp(i p_h θ),

with a normalized fixed smooth compactly supported φ in (−1,1). The class function itself is proportional to u_h/sin θ, with support away from both endpoints and normalization in (2/π)sin²θ dθ. For target t=0 use center 2δ_h instead, so its support stays away from zero while θ/h²→0. Extend the state to every edge of a periodic cubic graph by the full-word pullback. The selected plaquette then has deterministic target in the required Born sense. Each one of its four boundary Casimirs acts as the same bi-invariant radial Casimir; orientations may differ but Casimir is unchanged. In u-coordinates it is C=(−d²/dθ²−1)/4 on the Dirichlet interval, since a spin-j character corresponds to sin((2j+1)θ). Direct differentiation gives

    ||(4C/p_h²−1)u_h|| = O(1/(p_h δ_h)+1/(p_h δ_h)²+1/p_h²)→0.

By |sqrt(x)−1|≤|x−1| for x≥0 the true area divided by A h² converges to one in mean square on *every* boundary edge. Other edges can be trivial. At each occupied vertex only two directions carry spin; the oriented cubic AL volume annihilates the whole state, so every AL volume pulse is the identity on it. Thus this example sharpens the necessity theorem without pretending to recover a three-dimensional geometry or to establish a joint η(h) theorem for nonzero-volume Kasner evolution.

**Verification boundary.** ALWilsonPlaquettePlanckResolution.lean checks the exact finite spectral-band dimension and its cubic defect, arbitrary finite rational-laws Markov counting in doubled-spin units, the SU(2) Weyl radial transform, the wavepacket residual and the angular-shell scaling identity. The Hilbert-space tensor estimate, spectral argument, limit and sharpness proof are analytic in this note. For the physical area operators see [Ashtekar and Lewandowski, Quantum Theory of Geometry I](https://arxiv.org/abs/gr-qc/9602046), and for the graph volume see [their Volume Operators](https://arxiv.org/abs/gr-qc/9711031). This is a constraint on marked microscopic AL Wilson readouts with the stated area bound, not a no-go theorem for continuum LQG, for fixed physical loops spanning many cells, for all curvature observables, or for quantum gravity in general.
