[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual vacuum wave sources the original lapse and shift; compact nonlinear selection

Same equal-resolution vacuum Regge backgrounds and true + Jacobi modes
as continuum-regge-kasner-wave-stability.md. Here the measured nonlinear
observable is a base-edge equation/source of the **original 4D pure length
action**, not an added effective scalar stress tensor. Along the physical
constant-fiber-area contrast path it yields the gravitational energy and
momentum measured in the two-Killing reduction. These are not asserted
to be a gauge-independent local gravitational stress tensor in a general
spacetime. The result also distinguishes standing waves with a true
nonlinear continuum completion from an unbalanced traveling Jacobi
direction that cannot be continued to a smooth periodic polarized Gowdy
vacuum. We do not claim to have solved all second-order *finite*
inhomogeneous Regge equations.

## Exact finite object measured

At base vertex i let S_i be the circumferences on the actual LRS
background and ψ_i=δlog(Y/Z)/2 a genuine, finite, nonzero-k original-
edge wave. Set Y_i=S_i exp(εψ_i), Z_i=S_i exp(−εψ_i), keeping the orbit
area S_i² exactly fixed. This chosen physical parametrization includes
second-order rod changes; it is not three affine variations in arbitrarily
chosen length coordinates. Choose a smooth compact-in-time base metric
test B_ab. Perturb each original base squared link by σ times the
line-average of B_ab times its two affine coordinate tangents, giving a
single common scalar per edge. In the marked time/periodic-x grid the
resulting affine triangle metric variation tends uniformly to B and
is uniformly bounded in orthonormal charts by base regularity. 
In differentiation in σ at fixed Y,Z, the original corner-link square
differs from the base square by transverse endpoint shifts independent
of σ. All artificial diagonals have identically zero raw field row
throughout this two-warped-cell family. Thus ∂σS is exactly a weighted
sum of actual independent original Regge base-link equations, including
base diagonals, not merely a surrogate continuum functional.

The fiber rectangle term δ_B(i)Y_i Z_i cancels identically in the
contrast, *even when σ changes its curvature*. For the exact gradient
part of the true angular expansion previously derived, at fixed σ
the full finite-amplitude change is exactly
  2 Σ_{i<j} K_ij(σ) S_i S_j [cosh(ε(ψ_i−ψ_j))−1].
Consequently its ε² coefficient is Σ_{i<j} K_ij S_i S_j(ψ_i−ψ_j)².
The rest is the actual angular remainder R_N. For a fixed smooth
mode or finite superposition the finite ψ and its chord gradients
are bounded and converge (ordinary triangle interpolation incurs O(h)).
For two ε and one σ derivatives, each mixed-wall remainder is still
O(h/N²), and base-triangle remainders O(h²/N⁴): taking these physical
variations does not introduce arbitrary nodal h⁻¹ gradients.
There are O(h⁻²) base cells on a compact cylinder, h≍1/N=1/n.
Thus the *summed* remainder in this actual stress measurement is O(h).
The curvature singularities of the background do not add a hidden metric
term because the independent fiber rectangles were kept exactly fixed.
The affine local stiffness metric variation and uniformly convergent
fixed-mode first gradients give, for the original S_R=Σ Aδ,
 [ε²σ]S_R → ∫ sqrt(−g_B) S²
 [∂^aψ ∂^bψ − (g_B^ab/2)(∂ψ)²] B_ab.
This is the coefficient, not twice the coefficient. Multiply by
1/(8πG) for physical action normalization. The number defined above
is an original edge source on the actual finite *linear* solutions;
the wave is not being declared an exact finite-amplitude lattice
solution. For smooth prescribed finite contrasts the leading cosh
formula likewise has ordinary O(h²) Taylor remainder after summation.

## Independent measurements and a genuine compact selection rule

Use η=3T^(4/3)/4, area A=S²=4η/3, k=2πm. The lapse test B_ηη=X² l(η)
and shift test B_ηx=B_xη=−X² b(η)/2 give, respectively, the time
integrals of l E and b J, where
 E=(A/2)∫(ψ_η²+ψ_x²)dx,        J=A∫ψ_η ψ_x dx.
Conservation of J is also a direct consequence of (Aψ_η)_η=Aψ_xx
and periodicity. Consider the real traveling combination
 ψ=J₀(kη)cos(kx)+Y₀(kη)sin(kx) (k>0).
The two fundamental phases, not just a spatial cosine, matter here:
the Bessel Wronskian gives **J=−4k/(3π)** on every time slice.
Reversing the sine reverses the measured source. A standing wave
u(η)cos(kx) instead gives J=0 and E=A(u'²+k²u²)/4>0 off the trivial solution.

The *continuum* compact vacuum constraints in constant-area coordinates
are L_η=η(P_η²+P_x²), L_x=2ηP_ηP_x, P=log(Y/Z)=2εψ. Here the conformal
base metric has factor proportional to exp(L/2) A⁻¹/²; rescaling both
standard areal time and x by 4/3 produces this convention. Thus the
ε² coefficient requires ∫L_x^(2)dx=6J, zero for any periodic metric.
For the genuine unbalanced linear branch this gives −8k/π; at m=1
it is −16, not zero. This is a **quadratic linearization-stability
obstruction** to a regular compact *continuum* family in this sector.
It is not the claim that every discrete background has an exact
continuous translation constraint at finite mesh, nor that no two
oppositely directed waves can coexist. The Fock zero-total-momentum
condition in canonical-gowdy-physical-fock.md is consistent with it.

By contrast a standing wave has an explicit nonlinear **vacuum continuum**
completion with the same constant-area profile:
  L=L_bg+ε² [D(η)+2ηu u' cos(2kx)],
  D'=2η(u'²+k²u²)=6E.
Indeed the Bessel equation makes ∂η(2ηu u')=2η(u'²−k²u²), giving also
the full pointwise second constraint. With u(η₀)=0,D(η₀)=0 the
actual continuum longitudinal circumference divided by its unperturbed
value is exp(ε²D/4) I₀(ε² η u u'/2). The strictly positive averaged
backreaction is not needed to support the previously obtained linear
wave but is now read as a limit of original gravitational lapse-edge
sources. The canonical dust line independently treats related nonlinear
Gowdy lengths; this note derives the sources from the separate raw
length Regge action on genuine lattice Jacobi waves, not from dust or
a spin-amplitude weight. Reconstructing the full finite nonlinear metric
from those sources remains an additional problem.

## Receipts

continuum-regge-kasner-selfstress.py differentiates the finite unexpanded
four-dimensional wall-angle expression in an actual 12-vertex slab triangle
at N=3. With affine ψ=t+2x and area 1/4, varying g_tt by +1 gives 5/8
and varying g_tx by +1 gives −1 at order ε²; the latter test uses
B_tx=B_xt=1 rather than the normalized b above. The rational results
are independently reproduced from the exact flat-background expansion;
the angle-code evaluation is high-precision numerical, not an interval.
Stock 4.37.1 ReggeKasnerSelfStress, compiled source
590dda108e2222f52c3b266afd5a7017d45ef10801fbb32c95fdb9bda038d6be,
checks the finite coefficients, standing-wave quadrature, flux sign
and compact-mode normalization. The 4D tensor limit and continuum
constraints are analytic (for the latter see
[Torre, gr-qc/0206083v2, §II](https://arxiv.org/abs/gr-qc/0206083v2)).
