[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonlinear time-symmetric Schwarzschild initial data: the actual vertex Regge constraints and throat area

This is a SPATIAL (three-dimensional) Regge initial-data statement.
The vacuum constraints are R³=0 at extrinsic curvature zero; the
three momentum constraints then carry no extrinsic momentum. We use
the standard vertex scalar curvature K_i of the conformal
Einstein–Hilbert–Regge action, not zero deficit at every edge (the
Schwarzschild slice is not intrinsically flat). An actual constrained
family exists, not just small residuals evaluated on continuum data.

Fix grid-aligned nested cubes whose annular region Ω is bounded away
from the puncture and contains the full isotropic sphere r=M/2 in
its interior; take a sequence of dividing pitches h. Let
 y(x)=1+M/(2|x|), M>0,   g=y⁴δ,    K_extrinsic=0.
Boundary values are fixed to the sampled y, with a fixed number of
extra layers allowed if desired. For every sufficiently fine h there
are positive vertex factors y_i^h and actual flat tetrahedra of edges
 l_ij=|x_i−x_j| y_i^h y_j^h
for which EVERY free interior K_i=0 exactly. The factors satisfy
 ||D_h(y^h−y)||_{ℓ²(h³)}=O(h²),
 sup|y_i^h−y(x_i)|=O(h^{3/2}),   sup|D_h(y^h−y)|=O(h^{1/2}).
Here D_h is the axial first difference divided by h. The family
recovers M by a physical-edge conformal flux. Its least separating
area tends to 16πM², and any almost minimizing separator concentrates
at r=M/2. This is not a black-hole spacetime evolution, event-horizon
construction, or an assertion of all-edge stationarity of 3D EHR.
The same local constraint result applies to all smooth positive
harmonic y on a fixed box with holes, including Brill–Lindquist data
outside their punctures. Smooth physical reference:
[Brill–Lindquist, Phys. Rev. 131, 471 (1963)](https://doi.org/10.1103/PhysRev.131.471).

## The geometric constraint, and why its nonlinear residual is second-order

Triangulate each cube by the six standard Freudenthal chain tetrahedra.
Glickenstein's perpendicular-bisector structure
[arXiv:0906.1560, §5.3 Def. 37 and Thms. 24,34](https://arxiv.org/abs/0906.1560)
is exactly l_ij=exp[(f_i+f_j)/2] l⁰_ij, d_ij=l_ij/2, f_i=2 log y_i.
K_i=½Σ_{j~i}l_ij (2π−Σ_t β_(ij,t)) uses the actual tetrahedral
dihedral angles. The ordinary Regge boundary exterior-angle term is
included for a finite domain; the interior star formulas remain local.
The Schläfli derivative of E=Σ l_edge deficit is ∂E/∂f_i=K_i.
At a flat metric its linearization is
 dK_i[v]=−2Σ_{j~i}(l*_{ij}/l_ij)(v_j−v_i).
Every Freudenthal tetrahedron in the cube has its circumcenter at the
cube center; for the flat cubic lattice the axial Voronoi faces have
area h² and diagonal edges have zero-area duals. The circumcentric
sum equals this Voronoi area, also in the cospherical degeneracy
(same-center internal dual cells contribute zero). Hence the ACTUAL
flat derivative for all perturbations is −2h times the sum of six
axial differences. This is not an assumed Poisson finite difference
at nonzero curvature.

For a smooth f sampled about an interior vertex,
 K_i=h e^{f_i} k((f(x_i+hr)−f_i)_r),
with k real analytic near its zero tuple: the finite star consists
of shape-regular nondegenerate tetrahedra, lengths are scale times
analytic ratios and their dihedral angles are smooth there. The star
is invariant under r↦−r (a chain reverses in the opposite cube).
Thus the Taylor expression k for samples is even in h. The flat
derivative just computed supplies −2h²Δf. Remaining order h² terms
form a fixed quadratic Q(∇f). Determine it WITHOUT postulating the
continuum conformal transformation formula. Invert the Euclidean grid
about any c≠x_i: for Φ(x)=(x−c)/|x−c|² its exact chord lengths are
 |Φ(x)−Φ(z)|=|x−z|/(|x−c| |z−c|).
The Euclidean affine interpolation of the inverted vertices is an
actual flat embedding in the local star for small h. In fact its
simplex derivatives uniformly approach the nonsingular DΦ(x_i);
on the convex surrounding ball the PL interpolant differs from the
affine derivative by a Lipschitz perturbation of smaller norm than
its least stretch. Orientation reversal does not change intrinsic
flatness. Thus K_i vanishes IDENTICALLY there for f=−2log|x−c|.
These test functions attain any prescribed nonzero ∇f at x_i and
satisfy Δf=−|∇f|²/2 (the core checks its cleared 3D trace).
Consequently Q(v)=−|v|² for every v. Evenness, analyticity of the
finite star and bounded jets give
 K_i=h³ e^{f_i}(−2Δf−|∇f|²)+O(h⁵).
The estimate including a first derivative in any smooth compact
parameter family follows from the same finite Taylor bound (use
uniform C⁴-or-better data). In particular the true variational
residual in physical conformal coordinates is
 F_i(y):=∂E/∂y_i=2K_i/y_i=−8h³ Δy(x_i)+O(h⁵).
Harmonic y therefore has O(h²) error after dividing by cell volume,
but this estimate by itself would NOT prove exact solvability.

## From a residual to genuine exact K_i=0 on the nonlinear lattice

Put ||e||_1²=h Σ_axial_edges |e_j−e_i|², with e=0 on fixed boundary;
its corresponding h³ discrete L² is controlled by Poincaré uniformly.
Use the piecewise affine Freudenthal interpolant or zero extension on
the enclosing cube for boundary inequalities. Local shape-regular
norm equivalence + continuous 3D H¹₀↪L⁶ give the nodal inverse bound
 ||e||∞≤C h^(−1/2)||e||_1.
Fix a ball ||e||_1≤Ah² about the harmonic sampled y; A is fixed
before h→0. Its pointwise displacement is O_A(h^{3/2}), so the
ratios between neighboring vertex factors are 1+O(h), and all
tetrahedra remain genuine. It is vital that the Euclidean Hessian
in y coordinates is symmetric and scale-INVARIANT: E(cy)=c²E(y).
For interior i write H_ij=∂F_i/∂y_j. In every neighboring pair this
entry is h times a fixed smooth function of local positive ratios.
At a uniform y the Jacobian off-diagonal is exactly −8h for axial
neighbors, 0 for others. Thus throughout this ball its error from
those values is O(h²) per incident edge. Signed diagonal-edge
couplings need not form an M-matrix. In the difference quadratic
form they cost ≤Ch||v||_1²: every such segment is a bounded sequence
of axial steps with bounded overlap. Where a domain corner cuts out
a step, zero-extend Dirichlet v in the missing cube or choose the
axial edges of the same chain simplex. Fixed boundary-boundary pairs
give no contribution.

The ROW SUM cannot be estimated by taking absolute values of all
these O(h²) entries. At the base y it is O(h⁵), since
 Σ_j H_ij(y)=∂_c F_i(y+c)|₀
and the leading −8h³Δ(y+c) is independent of c. Here the sum includes
boundary neighbors as formal local variables even though v vanishes
on them. Furthermore this row sum h ρ_i(ratios) not only vanishes
at the uniform tuple: its first derivative in EVERY local direction
vanishes there too. Indeed F_i is homogeneous of degree one, so
Σ_j H_ij(z) z_j=F_i(z); differentiating gives
Σ_j (DH_ij(z)[w]) z_j=0. At z constant this is precisely the first
derivative of the row sum. Now the smooth ratios of y are 1+O(h),
and the ball changes them by O_A(h^{3/2}). The mean-value theorem
with that vanishing derivative gives a row-sum shift O_A(h^{7/2}).
Splitting the symmetric Hessian as the signed difference quadratic
form plus Σ_i(row_i) v_i² and using Poincaré bounds that potential
error by O_A(h^{1/2})||v||_1². All estimates are uniform on the fixed
domain for sufficiently fine h. Boundary rows are irrelevant (v=0);
neighbor coefficients appearing at a free-boundary edge follow from
the free row.
It follows H(y+e)[v,v]≥c||v||_1² on the whole ball, with c independent
of small h. Also |Σ_i F_i(y) v_i|≤C h²||v||_1 by the sampled residual,
Cauchy and Poincaré. Choose A>C/c with room and h small after A.
On the sphere ||e||_1=Ah², F(y+e)·e≥c||e||_1²−Ch²||e||_1>0.
The continuous action has a minimizer on this finite-dimensional closed
ball, not on its boundary (inward motion strictly lowers the action).
Thus a true interior stationary point with every F_i=0 exists; uniform
strict convexity gives uniqueness *inside this ball*, not globally.
The displayed value error follows by the inverse bound; the gradient
sup error follows by bounding each axial difference directly by
h^(−1/2)||e||_1 then dividing by h. This construction is fully
nonlinear in the finite mass M, on each fixed puncture-excluding
domain, and does not set curvature equal to its linearized stencil.

## Actual geometric readouts and their limits

The edge ratios recover each positive factor without an independent
matter field: along any triangle
 (l_ij/l⁰_ij)(l_ik/l⁰_ik)/(l_jk/l⁰_jk)=(y_i^h)².
Thus the conformal flux −(2π)⁻¹∫_S ∇(I_h y^h)·n dA in the specified
asymptotically Euclidean conformal chart is a length-based readout.
For a fixed enclosing smooth surface S its error is O(h^{1/2})
by the discrete gradient bound plus standard affine interpolation.
The limit is M for a single puncture, and the sum of the enclosed
bare parameters for harmonic multi-puncture data; the latter is
the total ADM mass at the common asymptotic end when all are enclosed.
We are not assigning an exact, chart-independent finite-box ADM mass.

Using the identity of the underlying affine simplices, the actual
piecewise Euclidean edge metric is uniformly bilipschitz to y⁴δ with
relative error O(h). Indeed every edge squared length is its Euclidean
one times y(x)^4[1+O(h)] uniformly in one simplex, and fixed shape
regularity controls the whole Gram matrix; the solved nodal error
is smaller than the O(h) smooth variation. This comparison applies
to general Lipschitz surfaces cutting tetrahedra, not just a
potentially anisotropically biased collection of coordinate faces.

For the one-puncture case let b=M/2 and R(r)=r y²=(r+b)²/r. Exactly
 R(r)−2M=(r−b)²/r.
On the annulus the closed 2-form ω=(2M)² times the radial pullback
of the unit sphere area has comass (2M/R(r))² in g. It is at most
one, strictly below one off r=b; its integral on a degree-one
oriented separator is 16πM². The test sphere r=b attains equality.
The bilipschitz bound now shows that the INFIMUM of the true piecewise
flat area of all such separators is 16πM²[1+O(h)]. In addition,
1−(2M/R(r))²≥c_Ω(r−b)². For any actual separator with area within
O(h) of that infimum, integrating the comass defect gives
 ∫_Σ (r−M/2)² dA_g ≤ C h.
Thus nearly least-area physical surfaces concentrate at the true
isotropic throat, not at an imposed inner boundary. The argument
asserts an infimum and a concentration estimate without presuming a
face-aligned or uniquely smooth finite-h minimizing surface.
No spacetime evolution, generic constraint branch, or Penrose
inequality for other Regge data follows. Stock a693b968 checks the
exact inversion chord in 3D, circumcenter degeneracy, inversion trace,
triangle observable, and sharp areal-radius gap. The geometric
variation theorem is the cited external input; the nonlinear
variational existence, analytic estimates and area comparison above
are analytic, not an end-to-end Lean receipt.
