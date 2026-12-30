[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Restoring the original, unreflected 4D lattice: exact prismatic decoupling of a curved wave
On the usual single-orientation Kuhn triangulation (all four coordinate
steps positive), the ambient simplicial graph has neither individual
transverse mirror as a symmetry. Nevertheless the genuine mixed xy
graviton has an EXACT, INVARIANT SUMMAND of the full quadratic Regge
action after a bounded local linear change of the raw lengths. No
large-n or small-curvature approximation enters the splitting. This
new fact promotes the three earlier interval-certified unreflected
Kasner boxes to an all-refinement curved-box result, with the same
physical traction, cubic shape work and quantum contrast as on the
transverse checkerboard, without equating their entire actions.

## The geometric identity responsible for the cancellation
Fix the nondegenerate original Kasner frusta; the following argument
actually allows arbitrary lower/upper widths and central clock in an
open non-null chamber, not necessarily a Ricci-flat background. Work
with spatially x,y-translation-invariant squared-edge perturbations.
Their time and z variation need not be harmonic. For any base step
subset S in {t,z}, at the correct initial slice/plane write four
values e_S,e_Sx,e_Sy,e_Sxy (e_empty=0). Define the measured mixed
difference D e=e_Sxy−e_Sx−e_Sy+e_S. Keep one such coordinate for
every legitimate orbit (including the tz case, whose raw txyz body
is independently a co-spherical null of this Hessian). Let E inject
these differences onto the corresponding raw edges spanning BOTH
x,y, setting the others zero; D E=1. For each base step the kernel
D e=0 consists of sums of variations that ignore y and ones that
ignore x. Indeed its four raw entries are
 (e,e_x,e_y,e_xy)=(e,e_x,e,e_x)+(0,0,e_y−e,e_y−e).
This holds also for the pure-fibre group where e=0. Transverse
translation invariance makes the lower base starting points agree.
The maps are bounded with bounded inverses, uniformly in resolution.

Take first a variation that ignores y; in particular δe_y=0 and
δe_{S+y}=δe_S for every step not containing y. Remove y from the four
Kuhn arrows: each three-dimensional base tetrahedron times the y fibre
is tiled by the four possible insertions of the y arrow. It is a
genuine flat four-dimensional prism with vertices (X_i,±l_i/2), the
X_i in a Lorentzian 3-plane orthogonal to the spacelike fibre. The
l_i are the actual positive local fibre widths. At every sufficiently
small parameter value s, the arbitrary varied base tetrahedra are
given their varied three-metrics and can be embedded individually,
with common face lengths as usual. Hold each l_i fixed. For base
square b_ij=(X_i−X_j)^2 the same-sheet lengths are
 B_ij=b_ij+(l_i−l_j)^2/4 and the positive-direction opposite-sheet
diagonal is D_ij=b_ij+(l_i+l_j)^2/4=B_ij+l_i l_j. Exactly the same
base-edge change occurs in both. This realizes the entire given
variation, not merely its smooth metric projection, as a path of
flat-prismatic fillings of the actual four-dimensional triangulation.
Neighboring vertical facets are glued isometrically and y copies are
periodic. The base tetrahedra themselves need not be flat ACROSS their
interfaces. In particular we have not assumed all changed edges can
be assigned a common globally flat coordinate embedding.

On this path, every *individual* opposite-sheet diagonal Euler row is
zero. By the Regge–Schlaefli identity only triangle area variations
times deficits remain. Hinges internal to a flat prism, or strictly
within the relative interior of a planar three-facet, have zero
deficit. A horizontal face lying entirely in one y sheet contains no
opposite-sheet diagonal. Each remaining genuine two-face is the vertical
isosceles trapezoid over an edge X_i X_j. Its two fine triangles have
the same signed deficit (or boundary exterior turn). Changing their
single diagonal changes the total proper area by zero. To check this
also for Lorentzian trapezoids, let l,u be the two fibre widths, b the
signed central base square, B=b+(l−u)^2/4 and D=b+(l+u)^2/4. The signed
Heron discriminants of the two triangles are 4l²b and 4u²b, with the
same sign. Their derivative contributions to the total proper area are
sgn(b)(l−u)/(8√|b|) and its negative. No Euclidean circumcircle or
flat-spacetime stationary equation is required. This proof applies at
time boundaries using the same intrinsic fixed-boundary term, and to
a fibre width that varies from vertex to vertex. It also explains why
the unreflected graph need not itself admit the transverse reflection.

It follows by differentiating the zero first variation *along this
actual family* that I''(e_without_y,Ew)=0 for every w. Repeat with x
in place of y. Consequently, for every raw metric variation f,
 I''(f,Ew)=I''(EDf,Ew).
In particular the raw Hessian times E equals D-transpose times the
restricted physical-plus-auxiliary Hessian. This is unsummed
off-shell geometric algebra, not a fitted projector. For horizontal
base triangulations induced on the two time boundaries the same
identity holds for their mixed response. The nondegenerate chamber
and the marked spatial translations are essential assumptions.

## Nonlinear, one-Killing consistently embedded base sector
The same proof has an exact finite-amplitude corollary independent
of any four-dimensional wave expansion. On a periodic triangulation
which is a staircase product of arbitrary three-dimensional base
tetrahedra with a spacelike circle, prescribe arbitrary positive
fibre widths l_i and arbitrary nearby nondegenerate three-dimensional
base edge-squares b_ij (matching along faces). Use the genuine Regge
action of the resulting four-dimensional prisms, not a continuum
scalar action. Its every opposite-sheet diagonal equation is identically
zero. The remaining raw invariant coordinates are the vertical l_i² and
the horizontal B_ij; their Jacobian with respect to (l_i,b_ij) is
nonsingular for l_i>0. Hence any stationary point of this reduced
length action, under the corresponding free/fixed boundary variables,
is stationary in every original interior length: periodic fibre
translation supplies equality of the raw copies. One may equivalently
fix original induced boundary lengths on slices comprised of full
fibres. This is an exact consistent hypersurface-orthogonal
one-Killing truncation, not a proof of existence for every base
boundary prescription, a twisted U(1) circle reduction, or general
nonlinear Regge convergence.

## Two regulators, one physical response
On the ordinary mesh the energy evaluated on E is the same per
rectangular cell as on the transverse checkerboard of the preceding
note. On the latter each cell is an independently reflected copy of
the ordinary local developed frustum, and the signs on E in that cell
give only an overall sign to the entire variation (cancelled in a
quadratic form). Both therefore have the IDENTICAL reduced operator
on xy, xyz, txy and the separate body null, including its two
auxiliaries, for every mesh spacing, clock, and z phase. Limit the
checker sequence to even n if comparing identical periodic lattices;
the ordinary mesh itself needs no transverse parity, so its algebra
and uniform estimates also apply at odd n. On prescribed pure-shear
boundary sources, the solution of the selected block actually solves
all original Dirichlet equations because of the exact congruence.
One need not assume the complement has no kernels: any homogeneous
complement solution has Df=0, no change in physical marked shear and
no change in its conjugate mixed traction. That shear is the intrinsic
angle (e_xy−e_x−e_y)/(2L_xL_y), NOT e_xy alone on a general raw solution.

Thus all sufficiently fine ordinary Kasner grids give convergence of
both genuine propagating k=2π, v=−3 cross columns to the independent
J₃,Y₃ transfer on T=1..1.3. Their mixed boundary traction converges
to −3.273450267877106… . Since the congruence holds on the entire
smooth trace-free modulus family (α^−2,α,α), the original cubic
shape-work coefficient converges to +4.108533921325134… on both
triangulations, by continuum-regge-kasner-cross-pressure.md. No
calculation of the complementary four-dimensional spectrum was
smuggled into this comparison.

For the weak-quantum four-arm contrast of
continuum-regge-graviton-box-contrast.md, the exact undamped splitting
is by a bounded congruence, not an orthogonal change of raw edge
coordinates. A proper-volume Gaussian diagonal in the original lengths
may mix the two blocks. This does not spoil the joint limit. In
local dimensionless matrix units the damping after transforming is
iρd²W with cI≤W≤CI, ρ=ε/Λ. One can also include all the other
transverse/Fourier sectors in the complementary block using normalized
spatial transforms. For an arbitrary real symmetric complementary
matrix A, ||(A+iρd²W22)^−1|| ≤ 1/(cρd²) by taking the imaginary part
of its quadratic form, even with nulls or near-resonances. Hence its
effect through the two off-diagonal damping insertions is at most
C'ρd² in the physical local matrix units, uniformly; undamped
physical-complement terms are exactly zero. Unmeasured boundary
values vanish. One may first take this Schur complement on all free
complementary variables; the bound applies also to its action on
physical endpoint lifts. The fixed determinant cancels in the four
arms. The two true signed auxiliaries and the stable physical
Dirichlet inverse are handled as in the previous note. This proves
that positive proper-volume-comparable damping, not necessarily
block diagonal, gives the same normalized finite-box visibility
0.2921595039611… when 4Λσ_aσ_b=1 for either mesh. It is quadratic
Regge, not the unfiltered EPRL measure.

Verification: nonfrozen, fully inequivalent x,y,z lower/upper widths
in continuum-regge-unreflected-shear-splitting.py: all 396 projected
raw Schlaefli coefficients checked as exact rationals, separately at
all three Laurent powers of the spatial phase, plus zero body row.
The analytic prism/Heron argument establishes all parameters; that
single rational fixture alone would not. Source SHA256 43b7d0b4… .
Core ReggePrismShearSplitting.lean ff938c0d… kernel-checks the
decomposition and supplied signed-area identities. This is two actual
discretizations sharing a physically identified summand, not general
Pachner invariance or a claim that their other graviton spectra agree.
