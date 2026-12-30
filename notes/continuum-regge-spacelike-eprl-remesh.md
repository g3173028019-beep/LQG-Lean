[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A curved Lorentzian Regge template whose tetrahedra all belong to the standard spacelike EPRL boundary sector

The static prism has real timelike tetrahedra, so it cannot simply be
declared input to the ordinary Lorentzian, SU(2)-boundary EPRL vertex.
Here is a distinct curved template on a Schwarzschild/RN exterior.
All tetrahedra are uniformly spacelike, every 4-simplex is Lorentzian,
and its actual measured boost hinges reconstruct the smooth spacetime
curvature. This template samples geodesic squared lengths of the
*smooth exterior recovered previously*. It is NOT the earlier solved
finite conformal/lapse branch transplanted, or a proof of its independent
edge field equations. Its purpose is to close the geometric causal-sector
gap and distinguish that from the still open full quantum state sum.

## An explicit integral tilt; no lightlike or timelike boundary tetrahedra

In static isotropic coordinates write the physical metric
−N²dt²+Y²(dx²+dy²+dz²), with 0<N≤1≤Y for the usual positive-mass
exterior. Use lattice coordinates with dual covectors
 a₀=dt, a₁=3dt+dx, a₂=5dt+dy, a₃=7dt+dz.
These are unimodular; primal steps are (1,−3,−5,−7) and the three
unit spatial steps. The temporal primal step is intentionally NOT
a timelike observer's worldline. Subdivide each chart hypercube
by the 24 Freudenthal chains. A chain facet normal is one of ±a_i
or a_i−a_j. In flat unit coordinates the causal margin
 n_time²−|n_space|² is at least 1 for individual a_i and at least
2 for every difference with i≠j (checked on all indices in stock
cb2ae601). The physical inverse norm is therefore strictly timelike
throughout the compact exterior, since N/Y≤1. Every facet's
three-metric is positive definite, so all triangles are spacelike
as well. The full Gram has nonzero Lorentzian determinant because
the four basis directions are independent and the background is
nondegenerate. Bound away from the horizon on a compact chart to
have uniform shape margins. This construction does not replace an
entire timelike interface of the old mesh by coplanar spacelike
faces, which would be impossible.

Take a slightly larger convex-normal neighborhood around each
interior star for small h. Assign to each shared edge the signed
squared geodesic interval in the smooth target, between its actual
chart endpoints (the short local geodesic). The endpoints determine
a single number independent of the incident simplex. An affine
simplex's Gram from the ten such lengths differs from the frozen
physical metric by O(h) after removing h². The uniform margins imply
it really is Lorentzian with spacelike tetrahedra; a shared tetra's
actual six lengths determine its common Euclidean intrinsic shape.
This argument is local on compact interiors and does not confuse
remeshing errors with the previously exact nodal constraints.

## Curvature, not only the pointwise metric, on this new template

Here is a direct frozen-cell argument for genuine boost deficits.
Use a common Riemann-normal chart on an entire finite hinge star.
At its center let b be the constant Lorentz Gram and R its actual
smooth Riemann. Vertices z_i=O(h) in these coordinates have normalized
locations B k_i+O(h) at the finite frozen stencil k_i. The exact
geodesic squared distance equals its flat chord value plus the
edge moment of the normal-coordinate quadratic jet
       k_ab(z)=−(1/3) R_acbd z^c z^d,
plus O(h⁵). To see the order, in normal coordinates the metric equals
b+k+O(h³), so the straight chord's quadratic action gives that
moment with O(h⁵) error. The locally unique affinely parametrized
geodesic differs from its straight chord by O(h³) in position and
velocity on [0,1] (Christoffels O(h), velocities O(h)). The linear
variation of the flat chord energy at fixed endpoints vanishes,
and cross terms against k and its derivative cost O(h⁶). This
also works for spacelike Lorentz intervals without assuming a
global positive energy minimizer. Thus normalized simplex Gram
perturbations from the comparison *flat embedded star* are h²
times those of this quadratic jet on the frozen stencil plus O(h³).
Comparing to the embedded normal-coordinate points first avoids
a spurious first-order coordinate curvature.

Finite-star angle/holonomy and metric projection functions are smooth
near these fixed nonnull shapes, using the signed near-identity
boost holonomy branch. The flat embedded star has identity holonomy.
Every true hinge boost is therefore O(h²). Its leading term is
the Regge *linearization* on the quadratic edge-moment jet on
the periodic tangent template; replacing the normalized embedded
points with their tangent stencil incurs O(h³) in boost. To identify
the complete aggregated tensor, the linearization must not be
replaced by arbitrary continuum angle formulae. The following
distribution calculation gives the identification:

1. For constant b, let I_h k be the piecewise-constant symmetric
metric variation whose squared-edge probes equal the straight-edge
integrals of k_ab v^a v^b (average over unit affine parameter).
Across a face its tangential-tangential components agree, so its
jump is a⊗ν+ν⊗a for a face conormal ν and a covector a with the
corresponding normalization. True linearized unfolding fixing each
tangent vector has L(u)=−ν(u)a♯, since Δk+Lᵀb+bL=0. In symmetric
orthonormal frame gauges its alternating generator is the face
spin-connection jump. Distributionally the linearized connection
form ω_ab,c=(∂_b k_ac−∂_a k_bc)/2 has precisely the corresponding
coefficient (a_a ν_b−a_b ν_a)ν_c/2 on that face (normalize ν as a
chart-unit covector for its face delta). Thus dω is carried only by
the oriented face boundaries, with coefficient given by the cyclic
sum of these genuine unfolding generators: exactly the linearized
hinge Riemann curvature 2-form. Exterior differentiation of the
oriented face current produces only its boundary, not a normal
delta derivative. This is linearized curvature in flat coordinates;
converting to mixed/lowered tensor densities is by the same constant
frame b and volume convention on both sides.

2. The distributional linearized Riemann of I_h k goes to that
of smooth k on fixed compactly supported tests, by continuity of
two distributional derivatives and local uniform convergence of the
edge interpolant. On an exact quadratic k its curvature is in fact
translation invariant across periodic cells: translating k changes it
by an affine symmetric tensor. Every affine k is a symmetric gradient
of a quadratic displacement X: the linearized Christoffels are
constant, hence integrate twice, with the leftover constant metric
part affine in X. Its true edge moment is 2b(v,X_j−X_i), precisely
the first variation of the chord of two moved vertices. Equivalently
I_h strain(X)=strain(I_h^nodal X) exactly on every simplex; the
continuous nodal displacement has zero linearized Riemann even as
a distribution. So these affine changes contribute no hinge at all.

3. Assign one copy of each hinge type to its periodic cell; pair its
oriented curvature current with constant forms to form the cell's
integrated tensor. The result per coordinate volume for a quadratic
jet is the same in every translated cell and at every h by quadratic
scaling. Absolute cell mass is O(h⁴): angle O(h²) times triangle
area O(h²), a fixed number of types, uniformly nonnull frame factors.
A smooth test changes O(h) upon moving such a mass into its cell.
Therefore the constant cell tensor equals the foregoing weak limit,
the exact Riemann of the quadratic metric jet. This identifies *all
components* without assuming that any one oriented boost alone
equals the corresponding sectional curvature times an arbitrary
dual area.

Return now to the varying smooth metric. Comparing the actual
normal chart per star to its tangent stencil gives O(h³) individual
angle error, hence O(h) error in the total tensor per unit coordinate
four-volume after the finite-type assembly; area/frame/coordinate
density conversions differ O(h) as well. Adjacent evaluation points
for one cell shift O(h) on smooth R. The normalized cell array thus
converges locally O(h) to the true smooth Riemann, with bounded
curvature variation and original hinge currents weakly convergent.
In vacuum Schwarzschild individual boosts therefore encode nonzero
Weyl curvature even though in four dimensions the Ricci scalar and
the smooth Einstein equations vanish. This curvature result requires
smooth geodesic sampling and a fixed regular periodic template; it
is not a theorem that arbitrary low-order Regge inputs converge in
every curvature norm.

## Where the standard quantum vertex can and cannot be attached

Each actual spacelike tetra supplies its genuine area-vector normals
in its rest frame, with exact closure and matching intrinsic shape
across a shared tetra. Each full 4-simplex is geometrically
nondegenerate. These are exactly the real Lorentzian geometric
critical configurations of the conventional coherent-state vertex;
compare [Barrett et al., arXiv:0907.2440](https://arxiv.org/abs/0907.2440)
and [Kamiński–Sahlmann, arXiv:1906.05258](https://arxiv.org/abs/1906.05258)
for the nondegenerate critical Hessian. The two parity-related
stationary phases, not a prechosen single quantum branch, are the
relevant comparison. Generic measured areas need not all be exact
common half-integer multiples; neither exact quantum closure for
arbitrarily rounded spins nor a global glued spin-sum saddle is
being assumed. Quantized local saddle neighborhoods and the rounding
of the assembled *classical* phase are handled separately. No
uniform dominance over the whole noncompact amplitude or Han
physical-volume double-box ratio follows from this remesh.
