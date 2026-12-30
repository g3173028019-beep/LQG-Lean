[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual fixed-physical magnetic backgrounds are stationary for every original compact AND Lorentz-frame variable

The previous configuration-to-configuration flux action required no
variation. A constant residual Abelian angle is in general NOT an
exact saddle of the original Han stack, because its local response on
+ and − central plaquettes differs. The following removes that defect
at finite regulator, not just at leading Maxwell order. It gives a
new, actually stationary physical sequence on the full original
integration space, not proof that any such saddle dominates the
signed physical vacuum or settles R(2C).

Let f_{σ,m}(θ) be the identity-normalized all-spin face amplitude on
σ exp(iθσ₃), all boosts zero. For fixed central sign σ, define
 L_{σ,m}(θ)=−log|f_{σ,m}(θ)/f_{σ,m}(0)|.
For all sufficiently large m and a small fixed |θ|≤θ₀,
 L_{σ,m}=−m log cos θ+g_{σ,m}(θ),  g(0)=g'(0)=0,
where g is even and has uniformly bounded derivatives through any
fixed order. Indeed f/(cos θ)^m is the true positive occupation
average with its fixed parity tag, times (cos θ)^(-d) times the
product of actual normalized higher-strand weight characters, where
d=m−N₁. Each product is an average of exp(i s θ) with |s|≤C(d+1)
by the original high-spin Casimir budget. Its k-th derivative costs
C_k(d+1)^k. Differentiation of the cos denominator only adds a
polynomial and (cos θ)^(-d−k). The existing uniform true occupation
moment E[(1.02)^d] bounds these costs after reducing θ₀. At θ=0
the actual face residue is 1 or χ_m, with |χ_m| bounded away from
zero for the specified fixed q>0. The uniformly nonzero even local
quotient gives the derivative estimates for its log. In particular
L''=m sec²θ+O(1)>0 and the normalized displacement L'/m equals
tan θ+O(|θ|/m), not identically tan θ on both branches.

### Exact finite-stationarity construction

Choose any fixed integers k_ij and central cohomology ξ=k mod 2,
with sign spikes at the double-wrap squares exactly as in the
curvature-floor note. For each orientation let A=n_i n_j. With an
odd spike solve the two actual constitutive equations
 L'_{+,m}(θ₊)=L'_{−,m}(θ₋),    (A−1)θ₊+θ₋=π k_ij.
For even k take θ₊=πk/A throughout. For n_i large and fixed k there
is a unique solution in the small-angle chart by strict convexity
and monotone inversion of both response functions. Both residual
angles equal πk/A+O(|k|/(mA)); the plus angle is better by another
factor 1/A when there is only one sign spike. Make the real closed
period-zero two-cochain with these residuals and the minus πk
compensation at each double wrap; it is the curl of actual periodic
diagonal links. At a compact-link variation every incident term is
a signed projection on the σ₃ Cartan direction, since a genuine
all-spin class trace at a diagonal element is invariant under its
Cartan centralizer (at a center its whole gradient is zero). Other
incident links commute with this axis. The two oppositely oriented
ij terms thus cancel for EACH link: they have equal displacement,
including when only one lies on the central spike. The transverse
SU(2) link gradients vanish too. In the fixed-sign small-angle
commuting sector the flux-angle minimizer is unique up to gauge and
unconstrained flat holonomies by strict convexity of the full sum.

This is ALSO stationary under actual noncompact site-frame variations.
At zero boost the compressed n=2j corner's first derivative is its
ordinary compact spin generator times the SAME γ for every n:
BoostPhysicalJets.slope gives the axial value iγ(n/2−j_z_index) and
rotation covariance supplies the other directions. The exact
boost-dependent left/right Haar link dressing from the physical
boost note cancels that infinitesimal generator at EVERY corner of
every strand, leaving vanishing first derivatives with the dressed
links fixed. The variable change has an invertible Jacobian at the
configuration. Since the dressed compact gradients already vanish,
the full gradient in the original coordinates, including all seven
independent Lorentz boosts/site, vanishes exactly. No implication of
full nonabelian Hessian positivity. Signature here refers to the
real signed integrated weight, not an analytic continuation choice.

### One subleading term of the measured physical action, not just its order m

Let s_m=L''_{+,m}(0). From actual magnetic weight exponents
n,n−2,…,−n, its exact value is (1/3) times the normalized positive
occupation expectation of the total Casimir E=Σ n(n+2)N_n at the
identity, since average squared magnetic exponent is n(n+2)/3.
In fact s_m=m+κ(t)+o(1), with a computable O(1) shift. Set z=t³ and
let high occupancies n≥2 have independent auxiliary geometric
weights b_n=(n+1)² t^{3−n(n+2)}/4<1 (probabilities (1−b_n)b_n^N).
For H=Σ_{n≥2}n(n+2)N_n, define r=H−3ceil((H−1)/3)∈{−1,0,1}.
Then
 κ(t)= E_aux[r t^r]/[3E_aux(t^r)] − 1/(t³−1).
Indeed at fixed H the true N₁=m−ceil((H−1)/3)−J. After removing z^m
the original occupation weight is proportional to (Π b_n^N)t^r z^(-J),
subject to nonnegative N₁ and omission of the empty state. By geometric
tails and the existing cutoff moment their truncation errors vanish
for these first moments. In the limit J is independent geometric mean
1/(z−1), and E−3m=r−3J exactly. This proves the shift from the actual
allowed species. Only n=2 mod 3 contribute to this auxiliary residue.
For example t=1.290525 gives κ≈−0.86627087 (decimal illustration,
not the bound). Its sign on the whole specified band already follows
from r/3≤1/3 and t³−1<3.

For two such exact critical configurations k,k' with the SAME parity
class and same sign spikes, the physical growing-box statement is
now accurate to absolute o(1) in log weight, not just o(m):
 log|W_m(k)/W_m(k')| =
 −(π²/2)(m+κ(t)) Σ_{ij}(k_ij²−k'_ij²) V/(n_i n_j)² + o(1).
Keep the ACTUAL rounded n_i in the leading m-times term. To verify it,
the common-sign coefficients cancel face by face; the quartic Taylor
remainder in any L is O(mθ⁴), totaling o(1). The two stiffnesses
differ by O(1), and the minority sign fraction is ≤1/A in each
orientation. Replacing it by s_m therefore costs O(V/A³)=o(1).
Angle adjustment in the quadratic action gives no first-order error
at common stiffness, since total flux per plane is fixed, and its
squared cost is o(1). Each V/A² remains bounded and the result follows.
The stationary equal-area k₁₂=k₃₄=1 sequence still approaches the
self-dual twisted projective half-charge background. This is not an
ordinary periodic SU(2) instanton nor a claim of physical-sector
probabilities. Stock b650828f checks the actual finite magnetic-square
sum and occupation deficit. The all-variable stationary and asymptotic
joins are analytic, not full kernel receipts.
