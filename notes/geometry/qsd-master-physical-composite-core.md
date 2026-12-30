[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No Casimir stabilizer needed: actual transported graph flux + volume + Wilson bracket have a common self-adjoint core

The previous physical graph transport result used an elliptic total-spin Casimir dominating the genuine new-edge transported flux, with |θ|<2. Here remove that stabilizer and its small-coupling condition. This is a precise infinite-dimensional domain and spectral-unitary result in the same true Master point sector, despite the earlier example in which a bounded Wilson operation fails to preserve the maximal volume domain. It does not introduce a physical Hamiltonian or claim that a spectral-group parameter is proper time.

## Actual composite observable on the physical optional-link sector

Keep H_opt from qsd-master-physical-graph-transport-closure.md: the rigid old graph with a physical optional integer-spin link a, genuine scalar elementary arcs at the other old stars, none at its endpoint vertices A=0,B=5, and all safe old colors j_e≥1. Its physical norm is the actual atomic spectral inner product of the published graph-changing Master on these genuine point states. All finite-spin waves form D_fin, a dense physical spin-network subspace. Define
     N=1+Σ_old 2j_e ,
with finite-dimensional spectral spaces H_n: the optional spin ℓ is bounded by the sum of the four old incident spins at an endpoint, by the actual Gauss invariant coupling. Thus N→∞ controls all colors including the optional edge, even though N itself counts only old edges.

Let Z be the preceding *actual* new-edge creation/removal transported flux J_(0,3)·Ad(h_a)J_(5,2). It has true 0→1 graph-creation and 1→0 return signal and preserves all old colors, hence N. Let V=V_A+V_B be the positive actual AL local volumes of the two undressed endpoint stars, including the optional link when present. It preserves all spin colors, hence N. Both are symmetric finite matrices within each H_n even though their unbounded global norms may grow superlinearly with n. All their finite-color matrix elements use actual geometry; no diagonal replacement of Z or V in the intertwiner space occurs.

Choose any simple old cycle γ and its real fundamental Wilson trace W, compressed onto the safe old-color physical family as in qsd-master-wilson-volume-domain.md. It commutes with the selected scalar arc multipliers and leaves the optional ℓ color unchanged. It is bounded self-adjoint on that physical sector and maps D_fin into D_fin; projection keeps all surviving old colors ≥1 and is only necessary near the lower safe-color boundary. For one chosen old edge f in γ define genuine physical squared flux C_f=j_f(j_f+1) and the symmetric real holonomy-flux bracket
     K=i[C_f,W] .
This is an actual physical spin-changing operator on D_fin (not a postulated clock generator). The exact color shifts of W on f are j_f→j_f±1/2, and the Casimir differences are j_f+3/4 and −j_f−1/4. Thus K shifts the OLD total N by one of finitely many integer amounts |δ|≤m (m is the number of γ edges) and its block norm satisfies
     ||P_(n+δ) K P_n|| ≤ C_γ n .
For clarity, decompose W both by the old f-color shifts and by total-color shifts. Each pure shift component is bounded by ||W|| by orthogonality of its source and shifted target color blocks. In the commutator it is multiplied on the source by the actual Casimir difference, bounded by a constant times n for all safe colors. Summing the finitely many shift types gives the estimate. This argument survives the physical safe projection exactly since it commutes with all color Casimirs. The operator is a physical commutator of connection and magnetic flux, with relative order one in old spin, not arbitrary graph hopping.

For arbitrary real coefficients α,β,γ_k define on D_fin
     A=α Z + β V + γ_k K .
No positivity of A is assumed. Its Z and V parts are symmetric finite matrices on each H_n, possibly norm O(n²) or n^(3/2). Its genuinely color-changing K part has at most linear block growth. We show **A is essentially self-adjoint on D_fin for ALL these real coefficients**. This is not a consequence of bounded perturbation of V (the preceding domain counterexample excluded that shortcut).

## Deficiency-index proof (no assumption on relative size of Z,V)

Let χ_R(n)=max(0,min(1,2−n/R)) for R≥1, the finite-rank spin cutoff, equal to one below R and zero above 2R. It commutes exactly with Z and V since they preserve old colors. On the K blocks, differences χ_R(n+δ)−χ_R(n) are bounded by m/R and vanish unless n∈[R−m,2R+m]. Together with the linear K block bound and finitely many bands, this makes [A,χ_R] a uniformly bounded operator, supported in the high-color tail on both sides (up to the fixed m margin). The estimate does not require any uniform bound on the large intra-block matrices Z,V.

For an alleged nonzero deficiency vector ψ satisfying A*ψ=±iψ, use χ_R²ψ∈D_fin. Taking the imaginary part of the defining adjoint equality gives
     ||χ_R ψ||² = |Im <ψ,A χ_R² ψ>|
                  = |Im <ψ,[A,χ_R] χ_R ψ>| .
The discarded term <χ_R ψ,A χ_R ψ> is real by symmetry on D_fin. The remaining magnitude is at most C ||ψ|| ||P_(n≥R−m) ψ||, which tends to zero; while χ_R→I strongly. Therefore ψ=0. Both deficiency indices are zero, and the closure of A is self-adjoint. This applies equally with either sign of α,β,γ_k; no small coupling, spectral semiboundedness, or elliptic total-Casimir stabilizer is needed. We make no assertion that its spectrum is discrete when the stabilizer is removed. The earlier stabilized composite gave compact resolvent under its stated conditions; the new operator supplies an independently controlled closure.

## Genuine common invariant rapid-color domain under its spectral unitaries

Define D_∞=⋂_(k≥0) Dom(N^k). This contains D_fin and is the same rapid-spin condition used to repair the Wilson/volume domain issue. Z and V preserve N and have polynomial block growth (optional ℓ≤const N; true finite number of flux triples). Thus they map D_∞ into D_∞. K is finite-band with linear block growth, so it also maps D_∞ into D_∞, as do the safe Wilson and local Casimirs. All finite products of these true geometric operators are defined there. Since D_fin is a core for A, D_∞ is also a core (it is contained in Dom(A) by direct finite-color approximations and includes the core). The same domain is stable under the full genuine self-adjoint spectral unitary group of the composite, not just under formal finite words.

Here let U(s)=exp(i s closure(A)) with s a spectral group parameter, not an established physical time. For every integer k≥0 and every ψ∈Dom(N^k),
     ||N^k U(s)ψ|| ≤ exp(C_k |s|) ||N^k ψ|| .
To prove this, put F_R(n)=min(n,R)^k, a bounded multiplier with bounded inverse. As above [A,F_R²] comes only from K and extends boundedly for each R (differences vanish if both n,n+δ exceed R). Since D_fin is a core, the bounded multiplier preserves Dom(A) and the commutator extends with its core formula. For |δ|≤m and valid n,n+δ≥1, the elementary discrete power estimate gives, uniformly in R,
     n |F_R(n+δ)^2−F_R(n)^2| ≤ C_(k,m) F_R(n+δ) F_R(n).
Indeed the difference is zero if capped on both sides; otherwise n≤R+m, adjacent positive colors differ only by a bounded factor, and the power difference is controlled by their maximal capped value to the power 2k−1 times the bounded shift. Multiplying by the linear K-block bound and summing finitely many bands yields the uniform quadratic-form estimate
     |<ψ,[closure(A),F_R²]ψ>| ≤ C'_k ||F_R ψ||² .
For ψ initially in Dom(A), differentiating its bounded F_R² expectation along the true unitary, then applying Grönwall, gives the displayed estimate at finite R in both directions of s. By density it extends at each finite R to all ψ. Monotone convergence R→∞ proves it on Dom(N^k). In particular U(s) preserves every such weighted domain and their common dense D_∞, with inverse U(−s) doing the same.

The conclusion differs from the failure of W to preserve Dom(V_v) itself. It is a controlled, invariant physical smooth domain and a nontrivial self-adjoint composite mixing true new-link graph changes (Z), actual local AL volumes (V), and old-color-changing holonomy-flux brackets (K). Neither an arbitrary uncontrolled Hamiltonian of full LQG nor a chosen physical clock was introduced. Spectral unitaries are properties of the constructed observable; they are not a proof of gravitational evolution.

QSDPhysicalCompositeCutoff.lean verifies the exact SU(2) doubled-color Casimir shift identities, the quantitative linear-bound finite-band ingredients, the cutoff support and Lipschitz estimates, and the Gauss optional-color cutoff arithmetic. Hilbert-space deficiency, weighted quadratic-form, Grönwall and physical-sector identification are analytic. No native Lean receipt is claimed for the full Friedrichs Master or its all-sector composite domain.
