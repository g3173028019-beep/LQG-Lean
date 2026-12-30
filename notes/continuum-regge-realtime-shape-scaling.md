[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed spacetime aspect ratio: a real nonlinear Regge cell can amplify a smooth small wall lapse into finite angular curvature
Here the timelike step and every spatial edge go to zero together.
The examples are shrinking local Dirichlet cavities, not a fixed spatial
macroscopic domain with independently propagated adjacent cells. This
distinction matters. Their *dimensionless* strain and angular deficit,
not their absolute length, stay physically distinguishable.

Take the symmetric bipyramids of continuum-regge-realtime-cavity.md
with spatial equator radius h, unperturbed central edge h L and fixed
timelike step d=h/16. Compare two fixed nondistorted shapes: L=1 on
the strict spatial Delaunay side, and L=4 on the other side. At all
times prescribe exactly the same smooth laboratory lapse function on
the shrinking walls, N(X)=1-kappa |X_perp|², kappa>0 fixed. The apex
lapses are 1 and every equator has lapse 1-p with p=kappa h². This is
not a drive of frequency 1/h, nor a changing rough function fitted to
each grid. All lateral spatial edge rods are held in the original flat
configuration. Start with exactly flat intrinsic spatial data, zero
canonical incoming central momentum. No artificial matter field.
The profile is a boundary gravitational driving prescription, not a
claim that a curved prescribed static metric solves continuum vacuum.

## Exact finite local evolution and geometric scaling
In one real time step all four-simplices are homothetic to ones of
spatial radius one, dimensionless time step sigma=1/16, and the chosen
lapse p. Proper lengths scale by h, the action by h² and the proper-
length canonical momenta by h. Thus in the genuine dimensionless
phase variables (y,pi)=(proper core length/h,physical momentum/h), the
original nonlinear Cauchy map is a SINGLE smooth area-preserving map
M_p, independent of h except through the measured p. Its local
existence follows directly from the nonzero slanted G, the nonzero
reduced twist and the original analytic Lorentzian Gram at this finite
sigma. The independent exact face-Gram check gives no null face of
any dimension for either original staircase shape at sigma=1/16;
small perturbations retain this same chamber. Cell shapes and ratios
therefore stay uniformly nondegenerate up to the stated stopping point.

The exact flat action Hessian yields half-trace
 1-4 sigma²/(4-L²)
for the true homogeneous time update. The stationary constant length
on the driven background, a nearby fixed point of this same nonlinear
map, satisfies
 y_e(p)=L+(4-L²)p/(2L)+O(p²),   pi_e=0.
Indeed the original constant proper row has F_p=A, F_l=-3sqrt(3)L/2
at flatness, with no finite-sigma correction at first order in p.
The two proper endpoint forces agree on this symmetric uniform cell
and vanish separately at a fixed solution, giving pi_e=0.
At p=0 a linear eigendirection of multiplier r has canonical slope
 K(r-r^-1)/(2 sigma) in (y,pi), from the actual two-end action;
in particular pi=0 is not tangent to either direction at L=4.

## The Delaunay cavity remains small on every fixed proper time interval
At L=1 the half-trace is 191/192, strictly inside (-1,1).
Linearize M_p about its nearby driven fixed point. These real
symplectic 2-by-2 matrices have uniformly bounded powers for all
small p: use the two noncoincident complex roots of modulus one,
with a bounded diagonalizing basis near the fixed unperturbed matrix.
The nonlinear remainder per step in a common tube is O(|Y|²) in
displacement Y from that fixed point. The initial |Y| is O(h²).
Variation of constants over at most T/(sigma h) steps bounds the
maximum by C h²+C (T/h) times its squared maximum. A stopping-time
bootstrap across the first possible doubling therefore gives
 sup_{0<=t<=T} |Y(t)|=O_T(h²)
on this genuine nonlinear finite-grid trajectory. The total fractional
change of core distance is O_T(h²), its absolute change O_T(h³),
and its induced slice angular deficit O_T(h²). This is not an
assertion of infinite-time nonlinear stability of an elliptic fixed point.

## Non-Delaunay: the same smooth lapse produces finite fractional strain
At L=4 the unperturbed half-trace is 769/768 and the growing multiplier
 r=(769+sqrt(1537))/768=1.0523497286... .
The initial (4,0) is a horizontal distance 3p/2+O(p²) from the new
saddle (y_e,0); since neither eigendirection has zero canonical slope,
its unstable component is a nonzero constant times p to lowest order.
This last step is why a linear growing mode alone would NOT be enough.

For detail, choose real stable/unstable eigen-coordinates of M_p about
the driven hyperbolic fixed point, bounded uniformly at small p.
Straighten its local C² stable curve (tangent to the stable line),
subtracting its graph from the unstable coordinate U. The exact
nonlinear step within a fixed small tube has
 U_new=[r_p+O(|U|+|S|)] U,
 S_new=r_p^-1 S+O((|S|+|U|)²),   r_p=r+O(p).
All constants are uniform near zero, and U_0=c p+O(p²), c nonzero.
The unstable magnitude increases by at least a fixed factor >1 until
a fixed small threshold; iteration of the stable inequality gives
 |S_j| <= a^j O(p)+C max_(k<=j) |U_k|²
for a fixed a<1 on a smaller tube (absorbing the S² and S U terms).
The sums of |U_j| and |S_j| up to exit are bounded independently of
p by the geometric growth/contraction. Taking logarithms of the
first exact update then shows the first fixed-threshold index is
 j_exit=log(1/p)/log r+O(1).
The physical proper length component of the unstable eigenvector is
nonzero. At exit, by reducing the threshold once, the stable and
coordinate-straightening errors are too small to cancel it. Thus the
true dimensionless shortest marked apex distance differs from 4 by
at least a fixed delta>0, independent of h. Its induced 3D angular
deficit about that edge differs from zero by a fixed amount (the
raw spatial deficit derivative is nonzero). The measured physical
exit time is
 T_exit=[2 sigma/log r] h log(1/h)+O(h),
 2 sigma/log r=2.4497554804... .
To this point every original interior row is solved and every cell
remains in the declared causal/shape chamber. No continuation past
large distortions, blowup at an actual singularity, or statement
about the smooth GR solution is needed or implied.

There is a separate pure initial-stability variant with *exactly flat*
lateral clocks p=0. At any fixed T choose h=T/(sigma n), a point at
small fixed nonzero length displacement on the local unstable curve,
and run its n inverse iterations as initial data. Smooth hyperbolic
contraction makes the initial dimensionless Cauchy disturbance
exponentially small in 1/h, while at T the measured dimensionless
length difference and spatial angular deficit are fixed nonzero.
Four-dimensional shape-regularity alone does not give a uniform
maximum-in-time local strain stability estimate for these unconstrained
Regge cavities. Conversely, no construction here shows instability
of a connected fixed spatial 3-manifold under full internal gluing:
these shrinking cells have physical Dirichlet walls, and neighboring
cell equations could constrain a mode absent in an isolated cavity.

Verification: original full Hessian b7318a57..., earlier analytic
finite-volume Cauchy construction, and continuum-regge-causal-scaling.py
5b71bf2a... exact determinants of all original subsimplices and exact
multipliers. Hyperbolic and elliptic nonlinear bounds are analytical.
