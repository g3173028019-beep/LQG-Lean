[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Removing the longitudinal rapidity cutoff in a physical middle-cell tube

The earlier compact positive chart did not integrate unrestricted rapidity, and the negative transverse fringe showed why positivity cannot be assumed. For the SAME normalized physical balanced middle intertwiners, all nine nonzero spins proportional to J, a genuine positive-H³-volume tube about one common geodesic now has **no axial cutoff at all**. For any sufficiently small fixed c>0 its signed real integral in the flat-positive phase has magnitude and positive real part of order J^(−13/2) for transverse proper radii c/√J. This is one power larger than the entirely compact c/√J chart. Combined with the two true noncompact end-domain filters and exact shared tags of physical-three-cell-polar-fan-channel.md it gives an actually connected three-cell selected channel of order J^(−156)(log J)^4, with ALL axial middle rapidities integrated. This still does not bound the unmarked 72-cell curved amplitude below.

On the axial subgroup itself there is an explicit positive integrated coefficient. The argument below also distinguishes this from an assertion that every integrand value or every transverse displacement is positive.

## 1. Exact flat-magnetic flow and its true fixed-rapidity limit

Fix the central node B at the origin of the hyperbolic normal space. Let four other nodes be at signed axial heights z_v along the same geodesic, z_B=0, and w_v=W_v/J, s_e=j_e/J in the limit. Write D_J=sqrt(∏_v d_Wv) and N_J=D_J F_J; the flat value of N_J is the crossing dimension M+1 with M=2W_B. With true coherent intertwiners normalized as in the preceding notes, the exact magnetic contraction is a weighted sum over down counts k_e∈{0,…,2j_e} satisfying equality of incoming and outgoing totals K_v at every node. The weight of a flow is

    prod_e binom(2j_e,k_e) / prod_v binom(2W_v,K_v).

It multiplies the genuine axial φ(z_Y−z_Z) and the actual magnetic boost coefficients t_(j_e−k_e)(z_w−z_v) on every directed edge v→w (or the common conjugate convention). For each fixed K_B=q the flow weights sum to ONE: traverse the cut DAG starting at B, distributing q marked strands without replacement among B's two outgoing bundles, then doing the same independently at each reachable node for its incoming marked total. Each node's probability is exactly the product of its outgoing binomial factors divided by its binomial factor at K_v. The remaining total arriving back at B is automatically q. This recovers the finite physical tensor normalization without fitting amplitudes.

Put p(r)=1/(cosh r+iγsinh r). At fixed integer k and fixed true axial r, the compact-spinor Beta integral gives e^(−iγj r) t_(j−k)(r)→p(r)^(k+1). Indeed set t=1−u/j in the true expression of physical-three-cell-polar-fan-channel.md. Polynomial powers of u are weighted by exp[−(1+e^(−2r)+iγ(1−e^(−2r)))u], with the real part positive. Standard splitting at t=1/2 gives dominated convergence for fixed r≥0; use the exact unitary/Weyl symmetry for r<0. The product of the macroscopic phases is 1 because Σ_e j_e(z_w−z_v)=0 for this conserved directed flow.

At fixed q the finite hypergeometric counts converge to q independent marked strands, each choosing at node v an outgoing edge e with probability s_e/w_v. Define the single-return characteristic multiplier

    Ψ(z)=E_path prod_(e on path B→⋯→B) p(z_w−z_v).

The cut graph is acyclic until it returns to B; every positive edge has strictly positive probability of being traversed. The q-layer therefore tends to (prod_e p_e) Ψ(z)^q. The q near M layers are its conjugate by the Weyl relation. At a generic fixed z with positive differences at the B-adjacent edges the true magnetic pole envelope and the hypergeometric marginal suppress q away from both endpoints geometrically, uniformly in J (see the screen below). We obtain pointwise almost everywhere

    N_J(z) → H(z)=2 φ(z_Y−z_Z) Re[(prod_e p_e)/(1−Ψ(z))].

No universal equality at z=0 is intended; actually N_J(0)=2W_B+1 grows with J. The exact single-route functions can also be evaluated backwards at X,A,Y,Z, then B. all-rapidity-middle-flow.py replays the entire one-marked-strand law as a rational generating polynomial and the finite two-marked corrections, and gives sample true-limit densities.

## 2. A B-incident magnetic trace estimate valid even off the axis

For arbitrary group normals, choose ANY positive edge e incident to B. Put s=n_e/M, n_e=2j_e; s stays uniformly positive. On either B side (incoming or outgoing), C:V_WB→V_je⊗V_other is the maximal-spin inclusion. Let T=T_je(g_v^−1g_w) be the actual edge compression. The trace of the other DAG contractions times (T⊗I)C, or its incoming adjoint, is bounded by ||(T⊗I)C||₁, since the remainder has operator norm at most one. An additional different edge with norm η multiplies this bound by η. Left/right SU(2) rotations of T do not change the bound: diagonalize T†T in its Cartan basis and use common-rotation equivariance of C. In the total-down-q magnetic basis the eigenvalues of the positive square are precisely E[|t_(j−k)(r)|² | q], k hypergeometric with n_e colored strands out of M. The trace norm sums their square roots over 0≤q≤M.

The genuine binomial pole bound gives |t|≤u^(k+1)+u^(n_e−k+1), u=(2cosh(r/2)−1)^−1. Sampling q strands without replacement yields E[u^(2k)]≤[1−s(1−u²)]^q (elementary symmetric mean bounded by the arithmetic mean to the q-th power); reflect q for the south pole. Hence with b=sqrt(1−s(1−u²)),

    ||(T⊗I)C||₁ ≤ Σ_(q=0)^M u(b^q+b^(M−q)) ≤ 2u/(1−b)
                 ≤ C(1+r^(-2)) exp(−c r).

The estimate is uniform in all spins of the proportional family and DOES NOT contain a spurious factor 2W_B+1. Near r=0 one can also use the finite trivial dimension bound. Since B has a positive edge to each of the other four tetra, one can choose r=max_v d(B,v). In Fermi coordinates (z_v,u_v,θ_v) along the axis with B fixed one has r≥max|z_v|. This gives an integrable four-dimensional dominating function C(1+|z|^(−2)) exp(−c|z|) for |N_J| on or off this axis. It is not an integrable bound for all transverse H³ volumes by itself.

## 3. The full axial coefficient is strictly positive at any fixed real γ

Thus D_J times the integral of F_J over all z∈R⁴ tends to C_ax=∫H(z)d⁴z. This coefficient is positive, not merely not-yet-observed cancellation. For θ=arctan γ, the function p(r)=cos θ sech(r+iθ) is the characteristic function of the everywhere positive density (cos θ/2) exp(−θu) sech(πu/2) in the convention E exp(iru). The genuine spin-zero φ(r) is itself the characteristic function of (π/4) sech²(πu/2). Products over edges, products along paths, convex mixtures over paths and positive integer powers all preserve positive definiteness on the real vertex height variables.

For the q-th summand φ prod p Ψ^q the four-dimensional Fourier density at zero is consequently nonnegative. For q=0 it is strictly positive: independent edge frequencies have everywhere positive continuous densities, and the reduced incidence matrix of the connected positive-edge graph has rank four. For example condition the non-tree frequencies to a bounded open box and solve the four signed divergences using any spanning tree. All Jacobians and four tree densities are strictly positive. Adding the zero-spin edge does not spoil this fact. The Fourier integrals here are absolutely defined. For the full sum one has 1−|Ψ|≥c min(1,|z|²), since some B-edge has height difference ≳|z| and has a fixed nonzero probability in the directed path. The absolute numerator decays exponentially by the spanning edge factors. So all q terms can be integrated and summed using the integrable bound exp(−c|z|)(1+|z|^(−2)), and taking twice their real part retains a STRICTLY positive result. No positive assumption for the ordinary four H³ normal integrals was used.

## 4. Positive-volume unbounded tube, compact fibers intact

Take all independent z_v∈R and 0≤u_v≤b_J about the same axis; the exact transverse volume per height is A(b_J)=π sinh² b_J. Parametrize N_v by exp(z_v K_z) exp(u_v K_θ)o. Using the true weak-simplicity variance bound of ideal-tripod-and-balanced-middle-readout.md, factor out common compact rotations at each v. The real edge operator differs from its axial value (up to these cancelling node rotations) by O_γ(√J b_J) in operator norm. This uses unitarity of the possibly very large intervening axial boost, not a Taylor expansion at bounded z. At almost every fixed z there are at least TWO positive B-incident separated edges. In telescoping one physical edge difference, use a different B-incident edge as the trace-norm screen of Section 2. Its true distance stays bounded below for this fixed z and small b_J; arbitrary compact rotations do not affect its screen. Consequently |N_J(off-axis)−N_J(axial)| ≤ C_z √J b_J; throughout, both are dominated by the same integrable height function. The scalar φ leg poses no exception.

If b_J=o(1/√J), averaging over the four exact proper normal discs and dominated convergence gives

    ∫_tube F_J dH³⁴ = A(b_J)^4 D_J^(−1) (C_ax+o(1)).

For b_J=c/√J fixed c, the limsup of the normalized averaged discrepancy from C_ax is bounded by ∫min(C_z c,2G(z))d⁴z, tending to zero as c↓0. Thus choosing one sufficiently small positive c gives a genuine positive real lower and finite upper of order J^(−13/2) for this NO-AXIAL-CUTOFF physical tube, D_J≈J^(5/2). If frame freedom matters one can average its indicator over a common SO(3) axis with normalized Haar; gauge invariance gives exactly the same scalar with a bounded marker. The result does not hold merely because a small positive chart lies inside the tube: it required the nonnegative Fourier density of the fully integrated longitudinal transport and the uniform trace screen. The all-direction negative fringe in the neighboring compact region remains valid.

AllRapidityMiddleTube.lean certifies the directed phase cancellation, finite route identity and scaling ledger. The finite path/semiclassical/real integral statements are separate analytic proof candidates. Neither this result nor sewing it into the marked open column allows the other spin and intertwiner channels or the rest of the 72-cell domain to be assumed noncancelling.
