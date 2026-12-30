[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual allowed quantum spin labels on the curved template: local EPRL saddle and absolute phase accuracy

The spacelike-facet remesh gives genuine curved Lorentzian Regge
shapes, but generic areas need not be proportional to exactly
half-integral quantum labels. One cannot evade this by feeding
arbitrary real spins into the physical vertex. On a compact interior
of the spacelike-sector remesh, the following construction uses
genuinely allowed quantum vertex labels at **every h**. It retains
both geometric parity saddle neighborhoods of the physical EPRL
integral, and can control the *absolute* rounding error in its
oriented internal Regge phase (or any predeclared finite set of
such physical probes), independently of the exploding number of
faces. It is not dominance of either parity, an integration over
all internal states or the entire noncompact amplitude.

## Genuine labels, nonzero local saddle neighborhoods

For each actual triangle set a_f=A_f/h², dimensionless, in a compact
positive interval by the strict spacelike geometry. Let J→∞ and
choose j_f as either neighboring **even integer** enclosing J a_f,
hence |j_f−J a_f|≤2; the same j_f is used by all incident simplices.
Integer spins are legitimate half-integral SU(2) labels; the even
choice also removes the π lift/wedge phases. The strict tetrahedral
polygon inequalities of the unrounded areas have a uniform positive
margin on the compact nondegenerate shape family. Thus for large J
the rounded spins obey the true admissibility inequalities and parity
at every tetra, even though the unperturbed shape normals need not
satisfy *exact* finite-spin vector closure with the rounded weights.
Use the actual coherent spin-network boundary vectors on these
normals; they are permitted labels of the physical integral.

Fix the usual vertex gauge (four SL(2,C) variables and ten projective
spinors, 44 real dimensions) and localized smooth cutoffs supported
around either of the two parity-related *geometric* critical points
of the normalized real ratios a_f. The local stationary-phase
argument here is for the original integral with the allowed j's,
not an assertion that its finite-j critical equations are solved
exactly by the unrounded normals. The physical coherent action on a
nonvanishing chart is linear in the spins, S_j=J S_a+S_d, d_f=j_f−J a_f.
Choose the usual Regge boundary phases. On these compact neighborhoods
e^(S_d) and all needed derivatives are uniformly bounded, since the
ten d_f are bounded; absorb it into the amplitude. At either limiting
critical point each wedge saturates its unit modulus individually,
so Re S_d=0 there, not a negative O(J) damping. All local branches
are fixed coherently; the original integer-label integrand, not
each separately factored local log, is globally single-valued.
[Barrett et al.](https://arxiv.org/abs/0907.2440) identify these
geometric points and phases; the [Kamiński–Sahlmann Hessian
theorem](https://arxiv.org/abs/1906.05258) supplies nondegeneracy.
On our fixed compact family after scale removal, take a finite atlas
of charts to the two isolated nondegenerate points per shape.
Normalized shape parameters stay uniformly away from degeneracy, so
local stationary phase with these compact controlled amplitudes gives
the localized contribution at each parity,
  J^(−12) c_±(shape) exp[S_j(x_±)] [1+O(1/J)] .
The ten dimension prefactors contribute J^10, the 44-dimensional
stationary phase J^(−22); their rounded ratios change by O(1/J).
The nonzero c_± is that saddle's true local measure/Hessian prefactor.
The local proof requires no extension of an integral with real
non-quantized *representation* labels and makes no claim about tails
outside the cutoffs. For the tensor product of the selected compact
vertex neighborhoods at **fixed** coherent geometric boundary/interior
labels, the relative product error is O(exp(C h^(−4)/J)−1); choosing
J h⁴→∞ controls this particular product on a compact four-region.
The product is a contribution at fixed data, not the glued quantum
spin sum. A sum of two parity oscillations can cancel even when each
localized contribution is nonzero.

## Absolute, not merely relative, control of an oriented curved internal phase

Choose a coherent orientation branch for this phase diagnostic. For
an interior face the signed adjacent Regge boost angles add to its
true signed boost θ_f, using the Levi-Civita gluing and conjugate
shared coherent phases. The doubled lifted signs are immaterial for
our chosen even integer j. The spacelike remesh proved |θ_f|≤C h².
Rounding j independently by nearest integers guarantees only an
O(h^(−2)) worst-case *absolute* error in Σ j_f θ_f because there
are O(h^(−4)) faces. Neither fixed-vertex asymptotics nor relative
spin precision is enough to control that growing phase.

For the single unweighted interior phase, keep a running discrepancy.
The two allowed even choices give contributions of opposite sign
(or zero), each of magnitude ≤2|θ_f|. At each face choose the sign
opposing the current discrepancy; starting from zero every prefix
has magnitude ≤2 max |θ_f|, by a scalar induction (the arbitrary
finite-list invariant is stock 8e4d3b83). Consequently one can choose
the actual common quantum labels so that
 |γ Σ_interior (j_f−J A_f/h²) θ_f| ≤ 2|γ| max_f |θ_f| = O(h²),
uniformly in the number of faces and in J. This is phase control
before taking exp(i·), not a comparison modulo 2π or an artificial
choice of continuous labels. It controls a chosen branch, not the
signs available to the full amplitude.

For any fixed finite number d of bounded real tensor/curvature
probes, collect their hinge weights into vectors w_f in R^d. These
can be θ_f times smooth compact test values and bounded components
of the actual spacelike-hinge sectional projector, so max||w_f||≤C h².
Write J a_f=2k_f+2p_f with 0≤p_f<1. In the box 0≤x_f≤1 impose
Σ w_f x_f=Σ w_f p_f; it contains p. An extreme point has at most
d non-endpoint coordinates: if there were more, a linear dependence
on those coordinates alone would give feasible perturbations both
ways. Round these at most d remaining coordinates to their nearest
endpoints. The resulting even labels 2k_f+2x_f satisfy
 ||Σ (j_f−J a_f) w_f|| ≤ d max||w_f|| = O_d(h²).
This selects *one* common genuine coloring for all the chosen tests;
there is no claim of such absolute accuracy for every test after
coloring, or for uncovered outer boundary corner angles of O(1).
The phase uses j, as in the standard vertex. The canonical area
eigenvalue uses sqrt(j(j+1)); its usual O(1/J) relative difference
from j should not be confused with this absolute phase bound.
Nothing here evaluates the full Lorentzian state sum over these
colorings, proves its normalization, or settles the Han finite
physical box double ratio.
