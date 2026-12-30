[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An actual four-dimensional Lorentzian Regge mesh of the static exterior

The earlier warped metric had generally curved timelike interfaces in
its Minkowski charts, not four-dimensional simplicial Regge blocks.
Here obtain an actual Lorentzian 4-simplex mesh, with a globally
consistent squared length for every spacelike, timelike and slant
edge, explicit circular/boost deficit for *every nonflat hinge*,
and quantitative continuum tidal curvature. The data are the genuine
coupled exterior metric/lapse/flux established before. At comparable
physical time and spatial resolution τ=λh with λ>0 fixed sufficiently
small, the measured 4D Riemann tensor approaches static RN,
Schwarzschild or MP with O(h) local cell-L² error. This is an explicit
classical Regge continuum correspondence. It does not assert that
every independent 4D edge satisfies the finite Euler equation, or
that a quantum spin-foam measure selects these geometries.

## All 4-simplex edges, and a common exact Minkowski realization

Time levels are separated by τ=2q. Fix any consistent total ordering
of the vertices to staircase-triangulate each spatial tetrahedron
times the time interval into four 4-simplices. Horizontal squared
lengths are the original s_ij at either end. A vertical squared
interval is −τ² N_i²; a cross-time chord i→j that occurs in the
staircase has exactly
                s_ij − τ² N_i N_j.
These data are manifestly the same whichever incident spatial tetra
is used. On each original tetra let N(x) be its true affine nodal
lapse, g the actual constant Gram; put
             g_tilde = g + q² dN⊗dN.
In the product of spatial (tetra,g_tilde) with one Minkowski time T,
map lower vertices to T=−q N_i, upper to T=+q N_i and leave spatial
positions unchanged. Horizontal chords and cross chords have the
required squares by exact cancellation (stock 1fc3c769). The
staircase maps affinely within each 4-simplex. If the duplicated
pivot is k, ∂T/∂t=N_k>0; the spatial component of dT is q times the
difference of the upper and lower directional restrictions of dN.
Hence every spatial fiber is parametrized monotonically from
−qN(x) to +qN(x), so all four 4-simplices actually tile this entire
Minkowski slab with no overlap. Every vertical side lies in a flat
hyperplane in this realization, sharing the same intrinsic 3-prism
across its spatial face. Top/bottom are two flat spacelike graphs
on each tetra, each with induced metric exactly g. Join successive
slabs by the isometry of these identical spatial triangulations.

There are no null simplices/faces for a uniform small fixed λ on a
compact positive-lapse, shape-regular spatial region. A simplex face
containing both copies of its pivot contains an exactly timelike
vertical chord and is nondegenerate since its other spatial directions
are linearly independent. Without the duplicated pivot, its spatial
projection is an affine-independent subset of a shape-regular
tetrahedron, and its slope in T is bounded by Cλ; choose Cλ<1.
Actual 4-simplex shapes at fixed λ are thus nondegenerate; no
lightlike-dihedral regularization or τ→0 at fixed h is required for
the curvature convergence below.

## Both sorts of actual 4D deficits, including their normalization

Inside each time slab the product realization is genuinely spatially
piecewise flat with time-independent g_tilde, cut off by graphs. Its
only nonzero interior hinge holonomies are rotations at timelike
triangles triangulating a spatial edge worldsheet, with the actual
ordinary deficit ε_e(g_tilde). The total timelike area per such
trapezoid is τ Nbar_e l_tilde_e, where
 l_tilde_e²=s_e+q²(N_j−N_i)². Subdivision changes neither angle nor
total area. A triangle inside a Minkowski prism, or on the open
vertical face between two prisms, has zero deficit away from these
actual conical sheets.

At the common boundary of two time slabs, horizontal spatial
triangles F now have a **true boost deficit**. Choose a normal
orientation −→+ to F, take a_±=∂_(n±)N in the two incident original
physical metrics, and d=|grad_F N|², the same on both sides. In the
transverse time-normal plane choose the signed convention whose mixed
sectional limit is R_(0n0n)=Hess_nn N/N. The measured rapidity is
 θ_F = 2[ asinh(q a_+/sqrt(1+q²d))
          −asinh(q a_−/sqrt(1+q²d)) ].                              (1)
Indeed the dot of the future unit normal to the *upper* graph with
the oriented normal to the vertical wall is
 q ∂_(n_tilde)N/sqrt(1−q²|dN|²_(g_tilde)).
The rank-one inverse gives D=1+q²(a²+d),
 ∂_(n_tilde)N=a/sqrt(D(1+q²d)),
 1−q²|dN|²_(g_tilde)=1/D.
Hence this dot is q a/sqrt(1+q²d), the sinh of the graph's transverse
tilt relative to the vertical wall. Across the face the upper
graph tilts differ by the indicated difference of rapidities. On
the lower graph of the next slab both tilts reverse sign, doubling
that difference in the complete loop. This is a Lorentzian boost,
not an ordinary sum 2π−angles. The horizontal hinge area is exactly
area_g(F). No other class of hinges carries curvature: away from
F the successive slabs glue across a whole affine spacelike graph
plane, and away from spatial edges adjoining spatial tetrahedra glue
inside a slab across affine timelike planes. Thus (1) and the conical
rotation exhaust the actual Regge hinges.

For instance the signed scalar Regge bulk action per interior time
step, divided by τ and with the conventional half-scalar normalization,
has the two pieces
 Σ_e Nbar_e l_tilde_e ε_e(g_tilde) − Σ_F area_g(F) θ_F/τ.
One must include the usual outer boundary terms when varying a domain
with boundary; this formula is the bulk hinge sum. The minus is
from the timelike normal sectional contraction, not a change of
Einstein sign. At fixed h the second term tends to −Σ_F area j_F,
i.e. the usual static Laplacian boundary divergence; the first tends
to the original E_N. In particular merely summing spatial Regge
angles would omit the full mixed tidal array even if the traced
term disappears after a boundary compensation.

## Original four-dimensional curvature at joint physical refinement

The true physical lattice lapse has bounded element gradients.
By the mean-value theorem applied to (1),
             θ_F/τ = j_F [1+O(τ²)]
uniformly, including a vanishing jump. Thus its cell density has the
same strong limit as the native lapse Hessian, with the proper-volume
normalization N_h and the actual time-normal plane. The plane differs
from the original spatial face normal plus the normalized coordinate
clock by O(τ) in incident charts. The true sheet area and changed
spatial tangent planes similarly converge to their old values.

Care is needed for ε(g_tilde), since an O(τ²) error in each normalized
squared edge naively would cost O(τ²/h²) in its curvature density.
There is an essential affine cancellation. In the full finite star
of any of the seven edge shapes, fix its evaluation point x and let
W=dN(x)⊗dN(x) for the smooth target. Changes to the normalized edge
squares of the star are q²[rᵀWr+O_(cell L²)(h)]: directional
differences of the *solved* lapse divided by h approximate the smooth
gradient in cell L² O(h) (including Taylor interpolation), and are
uniformly bounded. Likewise the initial normalized edge squares are
within O(h) uniformly of the single affine metric e^(2f(x))I on
the translated chain star. On the path which adds t q²(dN_h)²,
0≤t≤1, compare the deficit derivative to that at the constant affine
metric e^(2f(x))I+t q²W. The latter is identically zero on the
constant variation rᵀWr, since every constant positive Gram metric
embeds the entire Euclidean triangulation exactly flat. The actual
finite-star derivatives are smooth and uniformly Lipschitz on these
shape-regular sets. The order-h initial error, the O(q²h) L² path
error and O(h) L² direction error therefore give
        ||ε_e(g_tilde)−ε_e(g_h)||_(cell L²) ≤ C τ² h .
After division by h² this costs only O(h) for τ=λh. The earlier
seven-star calculation and its body-correction null direction now
give the same full spatial Riemann array on these true timelike
sheets. Boost hinges give the mixed Hessian, while normal/tangent
frame tilts add O(τ) times a uniformly cell-L²-bounded curvature
intensity (including any apparent mixed component in the global
computational chart). Thus together the *actual* timelike and
spacelike four-dimensional Regge hinges recover all Riemann
components in cell L² O(h), and their original surface-supported
measures converge weakly, uniformly over bounded time intervals.
Displacing these finite-type intensities to cells moves them by
O(h+τ), and their total variation stays bounded, justifying the
weak statement. Squares are taken only after cell tensor assembly,
giving the previous RN tidal and Kretschmann limits in actual
4D simplicial geometry as well, not distributions squared.

## Genuine 4D electromagnetic field and its energy

The spatial 2-form D_h=ι_(L_t)(dx¹∧dx²∧dx³) pulls back identically
from space onto every 4-simplex. It is closed distributionally from
the original face flux and zero spatial divergence, including
spacetime faces; choose the electromagnetic field F_h as its
Lorentzian Hodge dual up to the orientation sign. Then d(*F_h)=0
exactly. Its stress converges to the static electric Maxwell stress:
the actual Lorentz Gram in the common (x,t) chart is
 g_tilde(dx,dx)−[N_k dt−q(l−r)]²,
with l,r the lower/upper directional lapse covectors. It differs
uniformly O(h+τ) from the smooth static target; RT interpolation is
O(h) uniform. The ambient time coordinate versus T is fully included
in this Hodge star. On any compact exterior F_h→F uniformly per
simplex, so dF_h→0 distributionally for smooth source-free RN/MP
data, not by assuming that F_h is exactly closed at each h. The
actual dual magnetic fixed-flux energy (electric Hamiltonian sign
convention) integrated on one whole slab is exactly
 τ Σ_t Nbar_t |t|₀ [L_tᵀ g_tilde L_t/sqrt(det g_tilde)].
This follows in the genuine product realization: D is purely spatial
there, and at x its Minkowski-time fiber has length τ N_h(x), not
the constant τN_k of any one staircase simplex. This checks that
stress/energy normalization is geometric. The original 3D canonical
weight D_N J and −J_N differed at variable lapse by the controlled
discretization effect already recorded. Do not call the restricted
4D action's independent edge equations exactly solved or end-to-end
Lean certified; finite chord/Gram/normal/area identities have the
stock receipt, while the curvature limit is analytic.
