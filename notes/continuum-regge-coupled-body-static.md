[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Simultaneously solving the nodal constraints, physical adjoint lapse and the charged shape force

The previous independent-edge result eliminated the fifth-power-per-cell
action defect at *fixed* solved conformal metric and lapse, potentially
spoiling their exact finite nodal equations. That tradeoff is unnecessary
on a fixed compact static exterior with |N|≥n₀>0 and Dirichlet y and
w=yN. On the same cloud-lane Regge discretization there is a nearby
solution where the interior conformal constraints, the full adjoint
lapse equations AND every actual body-diagonal equation hold exactly
and simultaneously. The remaining six independent spatial Euler
orientations are O(h) in local cell L² after normalization for smooth
static RN/Schwarzschild/MP data. This is an enlarged exact variational
sector and an all-row consistency statement, NOT an exact solution
of all finite spacetime equations.

## Local shape coordinate and elimination before solving the two nodal equations

Give each cube a dimensionless scalar η_C. Its sole body edge A→D has
 s_D=h² y_A² y_D² (3+η_C);
all other edge squares retain their old y-dependent form. For arbitrary
η held fixed, (1/2)D_y s_e[w]=(N_i+N_j)s_e on every edge. Thus the
previous true Hamiltonian, restricted to this enlarged shape family, is
 H(y,w,η)=(1/2) D_y I(y,η)[w],      I=E_Regge+J_flux.
Changing η integrates only the original squared-body derivative in
that cube: for geometry it is ε_D dl_D, with the true star contained
in C; the tetrahedral matter integrals also depend on no other body.
Consequently H−H₀ is an exact sum of independent cube terms,
 H=H₀(y,w)+h Σ_C T_C(y|C,w|C,h,η_C),    T_C(...,0)=0,
not a presumed local field approximation. Each normalized geometric
term is smooth/analytic for the finitely many unit shape variables
near the Euclidean shape; the field term has an additional h² with
the actual bounded RT flux-density data as parameters.

Choose one vertex value of y,w as its cube mean parameter (or use
the arithmetic mean); denote remaining differences by d. On compact
ranges bounded away from y=0,w=0 the following cancellation is
uniform. At h=0, every individual marked conformal derivative of
the sole body dihedral at the unit chain is zero: stock ff9a8b08
checks all four. Thus ε_D at η=0 is O(|d_y|²) for completely arbitrary
nodal differences, not only smooth quadratics. In (1/h)∂_η I its
smooth length prefactor does not change this order. Taking the first
directional derivative in y with w costs one power of d_y only when
the direction is d_w, and varying the common y value preserves the
second-order zero. Consequently
 ∂_η T_C(y,w,h,0) = O(|d_y|²+|d_y||d_w|+h²),
and both its value and every first (d,h) derivative vanish at
(d,h)=0 for each common y,w. The field contribution starts at h².
Meanwhile ∂²_η T_C(y,w,0,0)=−yw/2 at uniform y,w. This is the true
body stiffness of the previous note, with the y⁴ change to the
square coordinate and the constant N=w/y. No nearly zero denominator
is hidden, since the lapse is assumed separated from zero.

The finite-dimensional analytic implicit theorem, uniform over the
compact common-value/flux-parameter sets, therefore eliminates η
locally and uniquely by an analytic η*(y|C,w|C,h) with no terms of
total degree 0 or 1 in (d,h). At the optimum T_C*=T_C(...,η*) has
no terms of total degree below **four** in (d,h): integrate ∂η T
from 0 to η*=O((|d|+h)²), using the same bound on the driving force
and bounded second derivative. This argument allows arbitrarily
non-affine local test differences. In particular whenever |d|≤Ch,
the uniform bounds on its derivatives are
 T*=O(h⁴),  T*_(d)=O(h³),  T*_(dd)=O(h²).
Common-value derivatives preserve the displayed orders. This controls
the *coupled* nonlinear problem after eliminating each body exactly;
a small value of an action alone would not control its equations.

## The mixed elliptic nodal problem remains invertible

Use the previous Dirichlet discrete H¹ norm on each of u=δy,v=δw.
On energy balls of radius A h² around the smooth sampled data, the
inverse nodal estimate gives maximum perturbation O_A(h^(3/2)), so
every neighbor difference in the local background is O(h). Let
K=h Σ_C T_C*. The preceding bounds and bounded star overlap give
 |DK[(u,v)]| ≤ C h² ||(u,v)||₁,
 |D²K[(u,v),(p,q)]| ≤ C h² ||(u,v)||₁ ||(p,q)||₁.
For example a first difference term costs h⁴ Σ |δu_C|, a common-value
term h⁵ Σ |u_C|; insert the h³ volume weights, divide δu by h and use
Dirichlet Poincaré. In the bilinear form the difference×difference
term costs h³ Σ |δu_C δp_C|; mixed and common terms have another
one and two powers of h. The same bounds hold for w perturbations.
This is a uniform operator statement, not only fixed smooth tests.

At η=0 an exact conformal-constraint/adjoint solution (y₀,w₀) with
H¹ sample errors O(h²) was previously constructed using the fixed-flux
harmonic families. Its nodal Hessian for H₀=(1/2)D I₀(y)[w] has blocks
 (1/2)[[ D³I₀(y₀)[w₀],  D²I₀(y₀)],
       [ D²I₀(y₀),       0         ]].
The off-diagonal self-adjoint Dirichlet block is uniformly coercive.
The upper-left block has bounded H¹→H⁻¹ norm uniformly. Here is
the needed derivative justification: on a small complex disk in t,
y_s+t w_s is a smooth family bounded away from zero (y_s,w_s are
the exact smooth samples). The row-sum and difference-form estimates
in the Schwarzschild/charged proofs give uniform boundedness of
D²I₀ there and a change of at most O_A(√h) on H¹ balls of radius
A h², with complex absolute values. Those estimates use smoothness
and homogeneity, not that y_s+t w_s solves the constraint. Indeed
the leading constant shift derivative of −8h³ Δ(y_s+t w_s) vanishes,
while the bounded Maxwell potential has size h³. Since y,w each
differ from y_s,w_s by O_A(h²) in H¹, y+t w stays in those same
complex balls. Cauchy's formula for the derivative in t gives a
bounded D³I₀(y)[w] and an O_A(√h) difference from its value at the
smooth base throughout the ball. Thus the real mixed block at
(y₀,w₀) has a uniformly bounded inverse: solve its second row first
for u, then its first row for v using the invertible elliptic block.
Its variation on the fixed-radius A h² ball is O_A(√h).

Apply this inverse to the gradient of H₀+K. At the old exact saddle
the residual is O(h²) in the dual norm because it is just DK. On a
ball A h² about that saddle the Newton map with inverse frozen there
has Lipschitz constant O_A(√h)+O(h²)<1. Choose A once to cover the
origin step, then h small; the map preserves the ball. Its unique
nearby fixed point, together with all the local η*, is an actual
finite critical point in all interior y,w and all body shapes.
Positivity/regularity persist by the nodal and shape bounds. Since
y>0 and w=yN, the w row enforces F_i(y,η)=0 exactly; the conformal
metric/lapse row at fixed N then agrees with the y row at fixed w.
The body row is a true independent edge variation, not a conformal
linear combination. For fixed-sign compact exteriors this is a local
existence/uniqueness result in the stated ball, not global convexity,
and the known interior redshift-zero treatment is not extended here.

The new y,w remain O(h²) in H¹ from their smooth samples. All normalized
hinge, lapse-jump and stress estimates used to derive the smooth
seven-edge coefficients still apply by the same fixed-star estimates
to the conformal base of these y,w (those estimates only required the
error bounds). Also η*=O(h²) uniformly. Retracing the actual local
shape interpolation of the previous note gives
 η*/h² → −(2/3) U,      U=E_x E_y+E_x E_z+E_y E_z,
with O(h) error in cell L². Equivalently the original squared lengths
change by −(2/3)h⁴exp(2f)U to leading order. The seven normalized
independent-edge rows then have limits a_r−k v_r as previously
computed, hence vanish strongly on all orientations whenever B=0;
one is exactly zero. On a nonstatic solution of the constraints/lapse
the nonzero smooth spatial tensor is retained instead of being
projected away by this seventh-mode elimination.

## Concrete scalar readout: the anisotropic O(h²) Maxwell contribution

For the *actual* normalized body coordinate above,
 H_η/h³=−N exp(f) U/3+O_(L²)(h) at η=0,
 H_ηη/h=−N exp(f)/2+O(h).
The second estimate is uniform on the small interval in use. Insert
η=h² z in the cube Taylor formula. At its local critical point the
dimensionless leading quadratic −z²/4−Uz/3 is U²/9; the genuine
on-shell action change at these original Dirichlet boundary conditions
therefore satisfies
 lim_(h→0) [H_enlarged−H_conformal]/h²
    =(1/9)∫_Ω N exp(f) (E_x E_y+E_x E_z+E_y E_z)² d³x.
The difference in H₀ caused by adjusting y,w about its original
stationary point is O(h⁴) globally by the bounded mixed Hessian and
their O(h²) displacement. Likewise the change in the total reduced
correction due to this small displacement costs O(h⁴) by its gradient
bound. Thus this coefficient belongs to the actual two on-shell
problems, not merely a fixed-metric probe. The anisotropy records the
chosen Freudenthal body diagonal and RT electric interpolation. On a
unit-sphere angular average of a radial covector its quartic angular
factor is 1/5, so the cell-density angular coefficient is N exp(f)
E_r^4/45 on a spherically symmetric smooth background. The quartic
is a cutoff correction, not a continuum QED or quantum-gravity effect.

Independent uniform-cell check: in a unit frozen chain let s=η/2.
Its Gram has one off-diagonal s between first and last chain axes and
determinant 1−s². From its actual inverse normal pair
 cos β_body=(1−s−s²)/(2−s²).
Its six-cell-average electric energy in unit conformal scale is
 h³[|L|²+(η/3)(L_x L_y+L_x L_z+L_y L_z)]/sqrt(1−η²/4).
The kernel evaluates the adjugate/angle and leading completed square;
the analytic elimination, energy estimates, implicit function and
asymptotic on-shell difference are separate from the stock receipt.
