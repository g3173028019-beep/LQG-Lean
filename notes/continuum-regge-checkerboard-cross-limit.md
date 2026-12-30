[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A propagating cross-polarized graviton on an all-refinement sequence of actual curved four-dimensional Regge vacua
**Result and change of regulator.** At fixed nonzero coordinate wave number
k=2pi on a unit T³, consider the genuinely curved Kasner exponents
(p_x,p_y,p_z)=(−1/3,2/3,2/3) and propagation along z. On the homogeneous
original-edge vacuum branch of continuum-kasner-discrete.md we use a
compatible transverse-reflection ALTERNATION of the 24 Kuhn simplices per
frustum, described below. For every sufficiently fine EVEN spatial mesh
there are genuine solutions of the full linearized length equations with
either prescribed endpoint shear, modulo the flat-inside-cell body null.
Their marked transverse angle converges uniformly on a fixed nonsingular
macroscopic time interval to the independently derived order-three
Bessel Dirichlet field. Both independent endpoint columns and their mixed
gravitational traction converge. This is not an extrapolation of the three
numerically enclosed original *one-orientation* boxes. Homogeneous vacuum
and physical rods are the same; the triangulations are precisely stated.
Only this cross sector/fixed k and nonconjugate endpoint problem is proved
this way, not arbitrary unstaggered perturbations or EPRL evolution.

## A true reflection symmetry without deleting independent edges
On a cube with lower coordinate indices j_x,j_y choose the signed axis
directions for its Kuhn triangulation as
 (1, (−1)^j_x, (−1)^j_y, 1) in time,x,y,z.
Start at the appropriate signed corner and take all permutations. Neighboring
cells induce identical triangulations of every common facet. Even periods
fit. Reflections about any integer x or y plane are now symmetries, along
with translations by two in x and y. Under these reflections the intended
shear has character minus in each direction, and is invariant under the
two-step translations. Any edge not spanning x or not spanning y is fixed
pointwise by some corresponding reflection, so its variation must vanish.
Each edge type spanning both has exactly one orbit per time/z location,
with variations related by the product of its transverse orientations.
The only such types are xy, xyz, txy and txyz. This is an invariant block
of the FULL Hessian; any solution in it has zero equations in the other
blocks. It is not the assumption that all other equations can be dropped
on a mesh with no such symmetry. The finite graph checker enumerates
384 actual simplices, 512 distinct edges and the nine appropriate signed
orbits on one time-z square with a four-by-four periodic transverse cover.

Changing these triangulations preserves the genuine homogeneous nonlinear
Regge saddle, not just its sampled continuum approximation. All internal
hinges of a developed frustum, and hinges inside its flat three-facets,
have zero deficit. The curved elementary two-faces are rectangles and
isosceles trapezoids. Each is cyclic in its intrinsic quadratic metric.
The proper sum of its two triangle areas is stationary in its diagonal
at the cyclic shape, for either diagonal, as in the previous original-
edge proof. Its first derivatives with respect to ANY of its four
primitive side squares agree for the two triangulations: locally solve
the cyclic quadrilateral for its diagonal at given four sides and
differentiate its common total area, whose eliminated diagonal derivative
is zero (or use Euclidean cyclic area and continue the paired formulas).
Thus the individual primitive gradients are the SAME per geometric
two-face irrespective of flips; no unjustified transitivity of even and
odd lattice vertices is needed. Each longer added link has zero original
row by planarity/paired triangle cancellation. The true previous
homogeneous branch therefore solves the checkerboard equations exactly.
As in continuum-regge-kasner-cross-box.md, the longest body column of
the linear Hessian is zero by co-sphericity/Bianchi; set it to zero
or to any convenient smooth lift. Its nonlinear row has NOT generally
been removed from the original action.

## Frozen operator and a uniform gap for the two extra link types
Let d=1/n. Work in squared length units d²; write c_r=h_r/d for the
actual clock ratio, L_i,U_i for successive circumferences and q_r for
the xy shear (divide the signed xy edge by 2L_x L_y). Within this
character every cell is the reflected copy of the same unreflected
local quadratic form with the overall sign of its fluctuations reversed
as required. At one frozen orthogonal cube keep the five signed variables
A,B (bottom/top xy), C (txy), D,E (bottom/top xyz). At spatial character
one, restoring physical relative scales, its EXACT true quadratic form is
 Z/(8 c X Y) [(B−A)^2+(2C−A−B)^2]
 − c/(4 X Y Z) [(D−A)^2+(E−B)^2].
Here X=L_x,Y=L_y=Z=L_z are frozen physical circumferences; the formula
as used only requires Y=Z. Our explicit 24-simplex rational proof for
ALL such aspect ratios rescales inverse entries to (a,b,1,1), a<0,b>0.
Before reinstating the common 6V and metric rescaling, the matrix is
 [−b(a+1),0,ab,b,0; 0,−b(a+1),ab,0,b; ab,ab,−2ab,0,0;
  b,0,0,−b,0; 0,b,0,0,−b].
Use the exact area ratio delta log(A_triangle²)=δe_1/e_1+δe_2/e_2
for the two orthogonal chain legs and the original dihedral dyad.
Thus at frozen width the auxiliary block is diagonal and uniformly
invertible on compact aspect-ratio sets. Its two signs differ; we
solve the auxiliary equations, not minimize an indefinite form.
The physical time difference has strictly positive coefficient.

Use the actual clock from the previous branch where h_r∼d and
|c_(r+1)−c_r|=O(d), with all widths/velocities bounded; choose the
initial c small enough for uniform causal margins. Specifically, near
the stated orbit c_r=c_initial*T_r+O(d): the regular forward root
expansion h_new=h+h²/T+O(h³+d²h²) from the endpoint midpoint proof
on its O(d²) phase tube gives this by discrete Gronwall. c_initial=.35
has uniform non-null margins in the chosen T=1..1.3 box. At fixed
physical k the spatial character is exp(ikd)=1+O(d).
Introduce the trial lift D=(1+exp(ikd)) A/2 on each spatial slice
and C=(U_xU_y A+L_xL_y B)/(L_xU_y+L_yU_x) on each slab. The latter
is the intrinsically flat txy face completion from the preceding
note. Using (A+B)/2 instead would change this particular smooth lift
only by O(d²), but the stated face formula fixes our convention.
Write the two independent auxiliary variations as their deviations
from these lifts. All coefficients are analytic at the compact set
of allowed scaled shapes and have fixed finite incidence/degree.
Compared at each row to its own frozen cube, entries change by O(d).
Consequently the full auxiliary block H is an O(d) perturbation in
both l²/l-infinity norms of its signed diagonal frozen block (add the
two incident coefficients for xyz). H has a uniformly bounded inverse
in both norms. Physical-auxiliary coupling R has entries O(d) and
bounded incidence. These statements do not need exact decoupling of
all curved-curved entries or a numerical tolerance. When an endpoint
xyz length is prescribed its deviation is fixed at zero; the same
bounds hold on the remaining principal auxiliary block.

## Why the limiting shape action really is Einstein gravity
The following detail is important: a continuum equation may not just
be inserted after identifying the two kinetic coefficients. We use the
*scalar action* convergence theorem of [Cheeger, Müller and Schrader,
Commun. Math. Phys. 92 (1984), §5 Thm. 5.1 and §8 boundary treatment]
(https://www.cs.jhu.edu/~misha/Fall09/Cheeger84.pdf). This is used as
a mathematical input for fat *Riemannian* geodesic triangulations.
It does not directly state a Lorentzian wave or an estimate in the
full dual H² norm for general rough Regge degree-zero tensor tests.

For smooth fixed shape modes write the REAL metric family in the continuum
chart, with variation 2λ X Y q(T,z) dx dy and the other coefficients
unchanged. For two independent variations use polarization. Temporarily
replace the −dT² term by κ dT². Extend the chosen trial edge squares
holomorphically in κ,λ: only time-spanning background lengths have the
extra κ h_r², every shear variation is spatial and linear in λ. The body
may be picked to interpolate the smooth shear since its Hessian is null.
At each edge these true background plus trial lengths are equal to
the coordinate-midpoint metric contraction of its coordinate increment,
up to O(d⁴) ABSOLUTE squared length, including every first parameter
variation. Indeed the symmetric frustum time edges give midpoint widths
on spanned axes, plus squares of half-width differences on unspanned
axes; these last physical terms are O(d⁴). Purely spatial edges are
exact widths. The auxiliary averages give midpoint shear to O(d²)
in their dimensionless length perturbations for smooth fields. The
same holds when both time and z are spanned (body). The actual homogeneous
endpoint widths have O(d²) error from the exact Kasner values at their
actual clocks. All circle markings/periods are fixed. For real positive
κ the short smooth squared geodesic distance has this same midpoint
expansion with O(d⁴) remainder. Uniform positivity/fatness of the
real Euclidean meshes follows from the compact aspect ratios.

Uniform local estimate, also used below: on a whole star choose the
affine coordinates with the frozen metric and their quadratic Christoffel
correction to cancel its first derivatives (normal-coordinate Taylor
jet). The straight squared distances of the vertices in this tangent
flat space differ from the prescribed/geodesic ones by O(d⁴). Signed
angle derivatives in NORMALIZED squared lengths are bounded on all
the scaled nondegenerate simplices. The star of a flat interior
hinge has zero deficit. Thus the actual deficits are O(d²) uniformly,
and at a smooth exterior boundary the departure from half-flat is
O(d). The same estimates hold all along the segment joining the true
trial and Riemannian geodesic edge data. The first variation of the
Regge action has only delta A times deficit by Schlaefli, with bounded
proper-area derivative in UNscaled squared lengths. Thus the two
total scalar actions differ by O(d²): O(d^-4) interior edges each
cost O(d⁴)d² and O(d^-3) outer edges cost O(d⁴)d. The cited convergence
theorem therefore gives Einstein-Hilbert with the corresponding
boundary convention for each real smooth Riemannian parameter. For
interior variations one can equally extend smoothly past both time
ends, subtract the unchanged action, and use only the interior theorem.

Continuation is justified before differentiating. Join a positive real
κ to −1 through the upper half-plane. At the orthogonal frozen templates
the Gram minors are affine in κ (only one time coordinate); their only
possible finite zeros are real nonpositive. All needed face minors at
−1 are uniformly nonzero on this compact shape family. Pick a simply
connected narrow tube avoiding the zeros, including both real end
neighborhoods, and choose |λ| small uniformly. Continue the dihedrals
from the Euclidean branch; the paired Hessian is the real signed
Lorentzian formula of the earlier paper after removing the common
continued volume factor i. The zero deficit for the locally flat
star continues identically. Normal-coordinate Taylor estimates also
work for nondegenerate complex bilinear coefficients (only their
inverses and finitely many smooth coordinate derivatives are used).
Thus the HOLomorphic interior actions are uniformly bounded in the
tube: O(d^-4) terms times O(d²) area and O(d²) deficit; the boundary
terms are likewise bounded. The same holds locally uniformly in λ.
Vitali/normal families and the one-variable identity theorem, first
for κ at real λ and then for λ, extend convergence to the real
Lorentz branch and to derivatives in λ by Cauchy's formula. The
continuum smooth action is analytic along the same tube. Equivalently
argue by uniqueness of any locally convergent holomorphic subsequence.
This proves weak convergence of the *true second variations on smooth
fields*, not an operator norm theorem for unrestricted discrete gravity.

For any smooth v, the components of R(Iv), and of the trial physical
Euler vector at each interior time node, are O(d²) in unscaled local
matrix units. In fact each original interior squared-edge force for
the continued smooth family is O(d²) by the just-proved deficit and
area estimate; Cauchy differentiation in λ preserves that bound. Taking
a fixed local bounded linear combination gives the asserted lifted
rows. This is also valid arbitrarily near a prescribed temporal end
for an actual interior star. The stationary elimination correction
on two smooth fields is d^-1 <R(Iu), H^-1 R(Iv)>=O(d²) after the M=O(d^-1)
time levels are summed; the 1/d normalization comes from n³ cells
of area d². The smooth limit of the actual physical Schur form is
therefore the same true Einstein shape action. This argument handles
a possibly nonzero curved-temporal auxiliary relaxation without
assuming the flat interpolation is its exact answer.

## Stability, passage to real solutions and a macroscopic two-column transfer
Before eliminating the auxiliaries the lifted physical time matrix P
is tridiagonal Hermitian: a simplex spans only one time slab.
Writing normalized physical shear q rather than A, the real part
of the immediate off-diagonal is strictly negative with a uniform
margin by the frozen calculation. Its imaginary part is O(d).
The interior row sum P1 is O(d²) by the smooth-field estimate.
Expanding real quadratic terms into |q_(r+1)−q_r|² plus row sums,
and bounding the remaining imaginary term C d |q_r| |Δq_r| by
Young's inequality, gives, for zero endpoints, the uniform bound
 d^-1 <q,Pq> >= c Σ |Δq_r|²/d − C Σ d |q_r|² .
Subtracting the Schur correction preserves this estimate since
||R||₂=O(d), ||H^-1||₂=O(1). Moreover for smooth test v the interior
components of (P−R*H^-1 R)Iv remain O(d²), by the infinity-norm
bounds. This last fact makes weak consistency sufficient, without
assuming smoothness of a sequence of unknown discrete solutions.

For clarity, suppose a homogeneous null or an unbounded response
persisted. Normalize its physical l²(d) norm to one, subtract any
fixed smooth extension of endpoint data, and use the preceding lower
bound to bound the first differences in discrete H¹. An unbounded
response has source from that extension of size O(d²) per interior row,
hence tends to zero after normalization in the mass pairing. The
one-dimensional affine interpolants are compact in C⁰, giving a
nonzero continuum limit with zero endpoints. Against a smooth compact
test, the true stationary equations converge: first approximate the
continuous limiting solution uniformly by smooth sampled functions;
in d^-1 times the sum, every test row is O(d²), so this uniform
replacement costs at most C times the sup error. Then use the smooth
action convergence. The continuum limit would be a homogeneous
Dirichlet null of the true order-three Bessel operator, a contradiction
on the nonconjugate interval. This proves eventual finite invertibility
IN THIS CHARACTER and bounded responses for given endpoints; apply the
same compactness and uniqueness to each of the two sources. The
physical q_h then converges uniformly. The independently stationary
auxiliaries are restored by −H^-1 R on top of the true lift, yielding
solutions of all original rows by reflection equivariance. Other
characters are not asserted to have invertible operators. The argument
gives convergence, not a particular power of d.

For the boundary mixed response test against a smooth extension of the
right source supported away from the left. The uniformly converging
left-source solution and its continuum sample have the SAME endpoint
values, so replacing it in this pairing produces no boundary error;
all interior Schur test rows are O(d²). Apply smooth action convergence
with the boundary term, or localize mixed Green's identity in the
interior. Terms depending on a single boundary metric cannot affect
this mixed Hessian. Thus the full gravitational endpoint traction,
not just an interpolated difference quotient, converges as well.

In conformal-areal units eta=3 T^(1/3), the continuum cross field
obeys q''+q'/eta+[k²−9/eta²]q=0. The two independent solutions
are J₃(k eta),Y₃(k eta), not the earlier J₀,Y₀ of the other principal
axis. See [Kofman, Uzan & Pitrou v2 §IV.B.1](https://arxiv.org/pdf/1102.3071#page=7).
For T=1 to T=1.3 (take the closest actual upper clock, converging to
1.3), nonconjugacy follows directly from the weighted Dirichlet
Poincaré bound (eta_f/eta_i)(k Delta eta/pi)^2<1, even before the
positive 9/eta² term. The normalized transfer on (q,eta q') is
F(k eta_f)F(k eta_i)^−1, F(x)=[J₃(x),Y₃(x);xJ₃'(x),xY₃'(x)].
Numerically approximately [−0.10019,0.050915;−19.31779,−0.16410],
determinant one exactly by the Bessel Wronskian. The original-endpoint
mixed gravitational momentum tends to −1/(6 M_12)≈−3.27345027 in
I_R=sum A deficit units, as fixed independently by the normalized
time-kinetic term. This is the continuum Dirichlet-to-Neumann limit
for a compact genuine vacuum graviton. It is not a finite-amplitude
wave, general triangulation invariance, or an all-spins sum.

Extent of checks: the analytic argument uses the specifically identified
Riemannian theorem and standard normal-family/compactness and ODE facts;
it is not a stock Lean proof of those inputs. The actual triangulation
and character orbits, and the decisive 25 frozen Schlaefli coefficients,
are checked in continuum-regge-checkerboard-cross.py and
continuum-regge-kasner-cross-frozen.py. Stock core
ReggeCheckerCrossLimit 53fa174051ece0b99c15e783d0aa5d21bf7adb608550c4d7ec0e508c50864e65
and ReggeKasnerCrossFrozen dfe125c6a15af1a00c2d4a86e158bfaa34b8596704025d703f85d9ce54d4f7ad
verify the component algebra. The three interval-certified unstaggered
boxes and the nonzero-v winding experiment remain separately available.
