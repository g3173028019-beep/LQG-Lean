[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed macroscopic box: nonlinear vacuum Regge solutions versus the Gowdy backreaction

Three *different complete finite nonlinear solutions*, not sampled continuum
residuals, with the same marked spatial periods, initial torus, two physical
orbit areas and quotient clock. Each computation retains every distinct
interior base strut, both spatial and oblique cross links, and both transverse
rods at all interior sites. The previous small-box 11×11 interval IFT
certificate is mathematically distinct: the multi-layer results here are
numerical, not a theorem for all refinements.

## Boundary experiment

Unit coordinate periods on all three axes. The unperturbed continuum metric
has X(T)=2T^(−1/3), Y=Z=S(T)=T^(2/3), T₀=1, T₁=3/2.
Impose initial longitudinal circumference 2 and orbit area 1, final
orbit area (3/2)^(4/3), and in **all** finite meshes fix
 C=2 Area(base strip)/(X₀+X₁)
  =3[(3/2)^(2/3)−1]/[1+(3/2)^(−1/3)]=0.49696936365....
This is a metric clock, not a fixed count of time steps. The upper and
lower longitudinal boundary meshes have equal arc length along their
respective orbit-space circles. X₁, the final measured quotient
circumference, is an output. Quotient lengths can be reconstructed
from the actual corner link square by subtracting the two measured
half-transverse width changes squared; it would not be correct to use
the polygon running along one fixed *corner* of tilting fiber cells
instead. Give the upper boundary a standing contrast by multiplying
the two rods by exp(±ε cos(2πx)); leave the lower rods equal.
For the nonlinear solutions take ε=0.0005. All these choices are the
same in physical units independently of n and the number M of slabs.

## What is actually solved

Using the exact warped 12-vertex four-cell action in
continuum-regge-kasner-graviton.md, each base triangle contributes its
true circular base-hinge deficit, six mixed proper trapezoid angle pieces,
and its share of the three transverse rectangle deficits. The last share
is derived from base Lorentz holonomy: in local inertial coordinates an
edge of signature σ has orientation-independent rapidity
ρ=(1/2)log[σ(dx+dt)/(dx−dt)]. On a positively oriented triangle,
the three contributions are A₀(ρ₀₁−ρ₂₀)+A₁(ρ₁₂−ρ₀₁)+A₂(ρ₂₀−ρ₁₂),
with A_i=Y_iZ_i. Changing orientation changes the sign of this angular
sum. This also supplies the fixed-intrinsic-endpoint boundary completion;
no fictitious row is required on a fixed boundary rod. A local analytic
automatic derivative takes all 9 independent base/rod arguments, and
the actual periodic rows are assembled. The earlier diagonal-cancellation
proof lifts their stationarity to every original simplicial interior
edge in the 4D subdivision.

With n cells in every torus direction and M time slabs, the system has
2Mn independent crossing base edges, three independent variables at
each of n(M−1) interior sites, and the free upper circumference:
n(5M−3)+1 variables and equations, including the prescribed clock.
Only the ε=0 starting solution is solved homogeneously. For perturbed
data all n spatial sites, including possible zero and 2k metric
responses and every intermediate shear, are released. The base a priori
has no required timelapse profile, shift, equal interior widths or
constant interior orbit area. Solve both the differentiated systems
for [ε²]X₁ and the original nonlinear finite system at nonzero ε with
its own Newton Jacobian. The following figures are for relative
output X₁(ε)/X₁(0)=1+C₂ ε²+... :

| spatial n / layers M | equations | C₂ from true Jacobian + force | direct finite ε ratio minus 1 over ε² | max nonlinear equation residual |
|----|----:|----:|----:|----:|
| 5 / 3 | 61  | 2.5872599 | 2.5871187 | 4.8e−14 |
| 7 / 4 | 120 | 2.8658828 | 2.8657754 | 3.3e−13 |
| 9 / 5 | 199 | 2.9995441 | 2.9994654 | 4.9e−13 |

Unperturbed X₁ values 1.74699766, 1.74708500, 1.74711767 approach
the target 1.74716093. Some finite edge combinations are soft: the
smallest whole-system singular values are about 8.63e−6, 2.03e−6,
7.04e−7. The upper-width adjoint row one-norms are about 27.2,56.4,96.3
instead of the whole matrix inverse norm; residual times that observed
sensitivity is <4.7e−11 in X₁. These are floating-point diagnostics,
not an enclosure of the complete nonlinear solutions or a uniform
inf–sup proof.

## Independent continuum comparison

Use η=3T^(4/3)/8, A=8η/3, k=2π; let u(η₀)=0, u(η₁)=1 solve
u''+u'/η+k²u=0. At linear order ½log(Y/Z)=εu cos(kx).
The nonlinear polarized vacuum constraints yield the mean conformal
coefficient D'=2η(u'²+k²u²) and the inhomogeneous term
2η uu' cos(2kx) (from unreduced Green–Wald conventions for P=2εu cos;
see [Green & Wald, arXiv:1304.2318, §III](https://arxiv.org/abs/1304.2318)).
The fixed-clock choice may change the constant areal-time slope at
order ε², but at fixed endpoint areas the background X(A)=2A^(−1/4)
is **independent** of that slope; its modification changes the O(ε²)
wave correction only at higher order. Reparametrizing the final
boundary by equal physical arclength changes its prescribed first-order
contrast only at O(ε³). Thus the reference observable for this same
experiment is unambiguously D(η₁)/4, not a change of period or clock.

The independent directed benchmark is
  3.23147156459917 < (1/2)∫η(u'²+k²u²)dη < 3.23147156459920.
It uses convergent J₀/Y₀ series, with the Euler constant cancelling from
the boundary-normalized combination, plus the primitive
F(z)=z²(u²+u_z²)+z u u_z, F'=z(u²+u_z²), z=kη.
The three complete finite solutions miss the continuum mean backreaction
by 19.94%, 11.31%, 7.18%, respectively. The finite sequence is promising,
but with only three meshes and soft unconstrained metric directions
there is **no claim of a rigorous nonlinear convergence rate or a closed
generic gravitational Cauchy limit**.

Files: continuum-regge-gowdy-fixed-box.py (all local physical actions,
AD, actual boundary solves and adjoint), continuum-regge-gowdy-target.py
(directed independent continuum target). Stock Lean 4.37.1
ReggeGowdyFixedBox, compiled source
dfab68ebf21d66c29e2d9ea7aa0fd3cf74856e5f876f016e56ec3b1ea5aeefb8,
checks the boost assembly and continuum Bessel primitive; it does not
kernel-certify the large numerical systems.

**Certification update.** The follow-up continuum-regge-gowdy-certified-feedback.md
independently encloses all six exact nonlinear roots with directed intervals
and measures the spatial boundary-momentum harmonic as well. The three-grid
trend still does not prove full nonlinear continuum convergence.
