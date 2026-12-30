[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A smooth vacuum gravitational wave from genuine polyhedral Lorentz gluings

This builds on the project's one- and two-front results, not another
two-screen variant. Given ANY fixed C² time-dependent symmetric
trace-free 2×2 matrix H(u), including changing polarizations, construct
on any compact interval a train of actual locally flat null-soldered
spacetimes approaching the smooth Brinkmann plane wave

 ds²=−2du dv+dX²+XᵀH(u)X du²,    X''=H(u)X,     R_uiuj=−H_ij(u).

We use Penrose's actual null-surface shift (see
[Podolský–Steinbauer](https://arxiv.org/abs/2205.07254), §2)
and compare [van de Meent 1106.5380v2](https://arxiv.org/abs/1106.5380),
which also constructs wavefronts/plane waves. The point here is
the simultaneous temporal/transverse limit for the physical ray
detectors and curvature, with explicit distinction between weak and
strong vacuum. This is not a new-solution priority claim or an
unconstrained quantum spin-foam derivation.

### Model and physical observables

At u_j=(j+½)δ, X=(x,y), H_j=[[a,b],[b,−a]] evaluated at u_j, shift
v by PL interpolation f_j of δ XᵀH_j X/2. For the plus part use the
ordinary grid and its vertex interpolant to A(x²−y²), A=δa/2.
For the cross part put s=x+y,t=x−y on an independently offset
diamond lattice, interpolate B(s²−t²) with B=δ b/4. Both are affine
on every cell of their common refinement. With affine f=w·X+c
the gluing between actual flat patches extends isometrically to

 (U,v,X) ↦ (U,v+w·X+c+½|w|² U,X+U w),    U=u−u_j.

Thus a crossing ray with u'=1 has X continuous, v jumps by f, and
its transverse velocity jumps by the actual patch slope w evaluated
at its actual crossing point, not on an unperturbed reference ray.
The affine relative gluing on each crease is the actual parabolic
holonomy fixing the shared null hinge. At intersections these
commute at a *single* wavefront; tidal evolutions separated by free
propagation at different u need not commute. At a crease the finite
geodesic branch can be ambiguous. The following bounds apply to
regular generic crossings or either specified adjacent continuation.

Throughout a true transverse cell, using width h in either coordinate
system, PL interpolation of x²−y² has exactly the error
u(h−u)−v(h−v), where u,v are the coordinates relative to the lower
grid lines. It follows, with no fixed sign assumption on a or b, that

 |f_j−δ XᵀH_j X/2| ≤ (|A|+|B|)h²/4,
 ||∇f_j−δ H_j X||_∞ ≤ (|A|+2|B|)h.

### An arbitrary smooth train, including longitudinal propagation

Drift for δ/2 in flat space, apply this measured kick, then drift
for δ/2. The ideal linear-kick propagation has
p' = p + δ H_j (X+δp/2) and X'=X+δp+(δ/2)(p'−p).
The actual PL step differs at the SAME initial data by (δe/2,e),
with ||e||=O(δh), uniform even when the crossed cell changes.

The exact smooth ray has local defect O(δ³) for this ideal centered
step: midpoint quadrature of X''=H X gives
p(u+δ)−p(u)=δ H_j X(u+δ/2)+O(δ³), and
X(u+δ/2)=X(u)+(δ/2)p(u)+O(δ²). Midpoint quadrature of p gives
the same local accuracy for X. Initial phases in a compact set stay
bounded on the fixed time interval. The ideal cell map has operator
norm ≤exp((1+sup||H||)δ) by multiplying the two drift and one kick
bounds. Thus the actual phase error at cell endpoints is
O(h+δ²) after O(1/δ) successive refractions. No Lipschitz property
of the discontinuous PL slope map is needed: compare its one step
to the ideal smooth linear map, which IS Lipschitz. No h/δ relation.
The position error stays O(h+δ²) between endpoints by free flight
and bounded smooth acceleration (the velocity inside a half-cell
need only be O(h+δ) accurate).

There is also a coordinate check on the actual longitudinal readout.
With g(ray',ray')=−ε, free flat drift gives
v'=(|p|²+ε)/2. Each cell accumulates δ(|p_old|²+|p_new|²+2ε)/4
on its two half drifts plus the actual jump f_j. For the target smooth
wave one integrates (|p|²+ε+XᵀH X)/2; trapezoidal quadrature of the
first term and midpoint of the last have O(δ³) error. The numerical
midpoint position differs by O(δ²) at one common initial phase.
The previous transverse O(h+δ²) error and f_j error O(δh²) therefore
give the same O(h+δ²) global longitudinal error at cell endpoints.
This is a fixed Brinkmann matching coordinate; the discontinuous v
inside an impulse cell is not claimed to approximate uniformly to
second order there.

### Genuine weak curvature and an observable focus

In this pp-wave class the curvature R_uiuj is linear in the transverse
Hessian of the Brinkmann profile. This can be obtained first for smooth
regularizations in u and X from the ordinary metric and then passed to
distributions: no product of Dirac masses enters. Equivalently the
relative null holonomy on each crease is the jump of the same gradient.
The actual measure is −Σ_j δ_{u_j} ∂_i∂_j f_j. Against an arbitrary
compactly supported C² tensor test (not only separated variables),
integrate twice by parts in X and use the uniform profile defect
O(δh²). Summing gives O(h²). Midpoint quadrature for the smooth
time-dependent tensor H against the test gives O(δ²). Thus the
physical curvature tends weakly with error O(h²+δ²); its Ricci
trace tends to zero while the radiative Weyl tensor need not.
This is NOT an exact vacuum statement at finite mesh. On any connected
transverse chart a continuous PL shift has gradient jump normal to
each common open edge. Its distributional Laplacian there is precisely
that signed normal jump; zero on every open edge forces every jump to
vanish and hence a single affine shift. For example the positive and
negative curvature combs of a plus pulse live on distinct lines, so
their total variation need not tend to zero.

As a physical detector take initially parallel rays at 0,e_x,e_y in a
constant-polarization zone H=diag(ω²,−ω²) long enough to include
π/(2ω). Their continuum signed screen area is cosh(ωu)cos(ωu).
It has a first simple zero at precisely π/(2ω). The actual three-ray
area is continuous (X continuous across the seams) and is uniformly
O(h+δ²) close, by the position estimate at and between endpoints.
The sign change and simple derivative give a real finite-aperture
collinearity and bound the error in its FIRST time by O(h+δ²). No
grid alignment, no smooth Jacobi derivative of the sawtooth and no
replacement by two isolated kicks. This extends to a simple crossing
of any finite smooth sandwich by the same argument.

**Audit:** fresh stock ReggeSmoothWaveTrain cbc54e3a checks actual
combined Cartesian/diamond profile and gradient, transfer of the
real patch-slope error through a full step, longitudinal kick, explicit
unit-determinant oscillator map and accumulation over arbitrary
numbers of screens. True u-flow, weak tensor pairing and caustic
limit are analytic, not yet entirely kernel-checked.
