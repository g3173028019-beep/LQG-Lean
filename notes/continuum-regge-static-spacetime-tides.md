[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Four-dimensional static tidal curvature from the actual coupled Regge–Maxwell data

Consider the fixed-sign static RN, Schwarzschild or MP exterior data of
continuum-regge-coupled-body-static.md; write N>0 for the exterior
orientation. Use **the actual lapse affinely interpolated on each
spatial simplex**, the actual six-edge flat Gram metric g_h there
(including its independently solved body correction), and its actual
conserved flux density L_t. They define a four-dimensional Lorentzian
metric on the product with a finite physical time interval:
      G_h=−N_h² dt²+g_h.
This is a genuine physical metric, not just a list of 3D constraints.
Its native Einstein tensor and *all* its Riemann components converge
as curvature measurements to those of the explicit static spacetime;
the source-free Maxwell equations have an exact inhomogeneous part
and a convergent homogeneous part. The construction is a warped lift
of solved spatial Regge data. Its timelike interfaces are not assumed
to be flat simplicial facets of a 4D Regge triangulation, nor do we
claim dynamical four-dimensional Regge equations for them.

## Local space(time) is flat; the two different curvature supports are measured

In each actual spatial tetra g_t is flat and N_h=N₀+p·x is affine in
its orthonormal coordinates. For κ=|p|>0 put r=N_h/κ, with the two
transverse flat directions unchanged. The time-radial part is then
dr²−κ²r² dt². Coordinates (r cosh(κt),r sinh(κt)) make it Minkowski
exactly; if p=0 the metric is already constant. Static spacetime
curvature lives entirely on the existing face worldvolumes and the
existing edge worldsheets, not in this open cell. This observation
also explains why arbitrarily substituting the continuum Kretschmann
in each *open* tetrahedron would give the wrong finite answer.

At a spatial face both induced spatial metric and the tangential
lapse agree, giving the same timelike induced geometry on the two
Rindler pieces. Orient their unit normals from − to +. With
K_ab=(1/2)L_n γ_ab, the jump has precisely [K_tt]=−N_h j_F and
[K]=j_F/N_h, where j_F is the already measured *intrinsic unfolded*
normal derivative jump; all tangential spatial [K_ab] vanish.
Thus the singular Israel Einstein form −[K_ab]+γ_ab[K] has no
time or mixed component, and equals (j_F/N_h) times the tangential
spatial metric. Equivalently its full sectional curvature is purely
mixed time-normal, as in R_(0i0j)=Hess_ij N/N for the orthonormal
clock 0 (curvature sign convention as in the previous spatial note).
At an edge the normalized clock e₀=(1/N_h)∂t is exactly parallel
along every purely spatial curve on each side. Spatial parallel
transport is that of the original g_h. The genuine conical holonomy
of a transverse small spatial circuit is therefore the rotation by
the original deficit ε_e, with no boost: the new edge curvature
is the familiar spatial normal-plane sectional curvature times its
worldsheet. In particular the magnetic time-spatial Riemann part
R_(0ijk) is zero. This accounts separately for the codimension-one
lapse layer and the codimension-two conical deficit.

More explicitly the spatial Riemann measure is the three-dimensional
hinge curvature tensor times the clock measure N_h dt; covariant
clock-spatial sectional components carry the face Hessian divided by
N_h. These are native interface/Regge curvature measures, with no
assertion that arbitrary products of coordinate distributions exist.
One can localize by excising small tubes around the spatial edges:
the lapse and its cell gradients are bounded for fixed h, so flux
terms from differentiating a lapse gradient at a tube of radius δ
are O(δ) per unit length, whereas the normal-plane holonomy of the
spatial connection is exactly ε_e. Likewise no extra vertex mass
arises from finitely many terminating edges (each contributes O(δ)
in a radius-δ ball) or faces (O(δ²)). This fixes the joint convention
instead of discarding curvature from an edge that lies on several
timelike interfaces.

The corresponding normal-clock Einstein identities read
 G^(4)_(00)=R^(3)/2,    G^(4)_(0i)=0,
 G^(4)_ij=G^(3)_ij−N_h⁻¹(Hess_ij N_h−g_ij ΔN_h).
Here each term uses the just described native measures. The exact
weighted curvature variation in the independent-edges note gives the
same spatial identities when paired with spatial Regge metric tests.
The exact finite lapse constraint of the mixed sector uses the
conformal derivative of the RT energy; it does not assert equality of
a line-supported Einstein and a bulk Maxwell tensor at finite spacing.

## All curvature components, Maxwell equations and physical tides

After assigning each original edge/face weight to its cell and using
any of its regular incident frames as specified in the raw-hinge
note, all components of the mixed curvature converge in local spatial
L² O(h): divide the previous Hessian estimate by the bounded positive
lapse. For spatial curvature the independent body deformation changes
the weighted edge rows by a scalar times
 (1,1,1,−1,−1,−1,1) plus O(h) in cell L², from the exact star stiffness
and η*/h² estimate. This vector annihilates *every* smooth symmetric
metric probe at that cell. Hence the *assembled* spatial Einstein
tensor still converges strongly O(h). Changes to face-Hessian
intensities are O(h), since changing a unit tetra shape by O(h²)
changes each unit normal/gradient by O(h²). Area and clock factors
are uniformly O(h) consistent. In three spatial dimensions the
entire algebraic Riemann tensor is fixed linearly by Ricci and its
trace, pointwise on each normal-plane hinge tensor as well as in the
smooth limit. Thus these estimates give the full 4D Riemann array
(not merely its contraction), strongly O(h) for cell intensities
and weakly for the original singular measures. They are uniform on
bounded time intervals since all fields are static.

With physical covector E_h♭=g_t L_t/sqrt(det g_t) and F_h=dt∧N_h E_h♭,
the inhomogeneous vacuum Maxwell law holds **exactly** on this warped
metric in the weak sense. Up to a fixed orientation sign, *_G F_h
is the spatial 2-form ι_(L_t)(dx¹∧dx²∧dx³). Its exterior derivative
vanishes because the true RT flux has canceling normal traces and
zero divergence, at every h. There is no time derivative. The other
law dF_h need not be zero at finite h: tangential E♭ may jump.
For smooth static solutions it converges to zero, including these
interface contributions. To see the quantitative statement, use the
interior derivatives of the piecewise-affine one-form P_h=N_h E_h♭
and its oriented tangential face jumps, i.e. the actual distributional
dP_h, not curl of a smoothed field. On smooth sampled y,N and the
given smooth face fluxes, the error in each P_h trace relative to
the exact P is O(h); its within-tet derivative is bounded, jumps
are O(h). Pairing all contributions per cubic cell (assign its lower
cube faces to it) telescopes to the differences of *upper* face
traces and those of the neighbor below. For each orientation this
trace moment divided by face area has Taylor expansion smooth target
value +h times a smooth local coefficient +O(h²): the unit template
is translation invariant, with shape and true face-flux quadratures
smooth in the finite jets. Differences with the neighbor below
cancel that first-order trace bias to O(h²), so division by h gives
dP+O(h). The true nodal values and independent body shape move each
of these face traces by O(h²) in cell L² (no differentiation: positive
uniform Gram bounds, solved H¹ errors, and O(h²) body coordinate).
Their differences divided by h therefore cost O(h). The original
derivative also converges distributionally by uniform convergence of
the 1-form on compacta. In the smooth RN/MP equilibrium d(N E♭)=0;
hence the honest native defect incl. jumps vanishes in cell L² O(h).
The Maxwell stress converges uniformly O(h) there. Together these
identifications recover the full 4D Einstein–Maxwell equations in
the measure limit, not an assertion of exact simplicial field
equations on all finite timelike/spacelike edges.

In RN put A=1−2M/R+Q²/R² and let s be proper radial distance so that
dR/ds=sqrt A, N=sqrt A. The native mixed sectional limits are actual
tidal accelerations (up to the conventional minus in geodesic
deviation): radial N_ss/N=A''/2, tangential (R_s/R)N_s/N=A'/(2R).
Writing x=M/R³ and u=Q²/R⁴, the independent orthonormal components are
 R_0r0r=−2x+3u,     R_0θ0θ=R_0φ0φ=x−u,
 R_rθrθ=R_rφrφ=−x+u,     R_θφθφ=2x−u.
Consequently the *square of the reconstructed cell tensor* converges
in local L¹ (Cauchy–Schwarz on the strong L² components). Its limiting
Kretschmann invariant is 48M²/R⁶−96 M Q²/R⁷+56 Q⁴/R⁸, with the separate
Weyl square 48(M/R³−Q²/R⁴)² and electric Ricci square 4Q⁴/R⁸.
Schwarzschild gives 48M²/R⁶ despite every open finite cell being
locally Minkowski. These are not squares of the raw delta measures.
The original Regge/face measurements supply the components; stock
caccbb87 checks the actual frame contractions, Lorentzian chart and
Israel time cancellation. Geometric weak/strong limit and physical
identification are analytic.
