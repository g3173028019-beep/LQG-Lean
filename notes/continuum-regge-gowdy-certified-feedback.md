[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Six actual nonlinear roots and a second local geometric response

This upgrades the multiple-layer numerical evidence in
continuum-regge-gowdy-fixed-box.md. The *same* fixed torus experiment is
now **certified at both ε=0 and ε=0.0005 on all three meshes**, and the
spatially nonuniform upper gravitational canonical momentum is measured
as well as the mean longitudinal circumference. There is still no
blanket proof of nonlinear convergence for all resolutions.

## A posteriori existence, not small sampled residuals

Use the true original squared base-link variables (including all the
oblique cross-time links), independent Y,Z rods in the interior and the
measured output X₁. Base proper expansions in each incident 4D cell
give its Schläfli row directly, as in the one-strip proof. Rod rows also
include the true angular deficit/boost multiplying that rod's derivatives
of the adjacent proper areas, plus the base-plane holonomy multiplying
the paired transverse rod. The independent interval implementation
does not differentiate the floating-point action code used to find
the candidate. Equivalence follows from Lorentz Schläfli after assembly
and the constructive elimination of all supplementary diagonals.

A 56-decimal defect correction polishes each proposed root, then 48-digit
directed interval evaluation of the raw rows and their entire Jacobian
covers the Cartesian box of radius 10⁻¹⁶ about the archived centre in
every coordinate. For a stored binary64 preconditioner P, check
 ||I−P J(B)||∞ ≤ ||I−fl(P Jmid)||∞
    + 8(D+4) eps (1+||P||∞ ||Jmid||∞)
    + ||P||∞ ||J(B)−Jmid||∞.
The last term is computed from the outward interval entries and
binary-rounded centres; the explicit binary64 product/norm guard
dominates standard dot-product accumulation, subtraction and summation
roundoffs here (the finite matrices lie far inside the normal range).
Check also ||P F(centre)||∞ < (1−bound)radius. The contraction
T=identity−P F is then a self-map of each closed box. This proves a
unique exact nonlinear geometry there and an invertible original
augmented Jacobian throughout; no authorization to discard any edge
row. This is local uniqueness in the small box, not uniqueness of the
global boundary-value problem. All six interval contractions were
<0.0014 (the coarsest <0.000015); representative largest-dimension
bounds are 0.000312 and 0.001371 at zero and finite amplitude.

For C=(X₁(ε)/X₁(0)−1)/ε² the directed enclosures, widened here for
legibility, are:

| n,M | dimension | actual nonlinear finite-amplitude circumference C |
|---|---:|---|
| 5,3 | 61 | (2.587118737, 2.587118739) |
| 7,4 | 120 | (2.865775430, 2.865775432) |
| 9,5 | 199 | (2.999465456, 2.999465458) |

These are enclosures of *actual nonzero-amplitude metric measurements*
on true nonlinear solutions, not intervals on an approximate Newton
step. The independently enclosed continuum **quadratic** comparison is
3.23147156459917…20; finite-ε corrections after quotienting by ε²
are not asserted identically zero.

## A second, spatially nonuniform measurement

On an upper equal-arclength boundary edge vary its longitudinal length
alone, keeping its transverse rods and marking fixed. The actual
original Regge conjugate momentum in the time-boundary variational
principle is proportional to p_i=2n X₁ times the upper squared-link
boundary row. This uses proper areas and *exterior* hinge angles from
the last incident base cell, including both mixed-trapezoid half-angle
pieces. It is a true boundary variation of the on-shell length action,
not a matter observable or a fitted continuum curvature model.

Independent continuum identification: in an orthonormal axis-aligned
upper slice let k_x,k_y,k_z be the three normal logarithmic expansions.
The longitudinal component of sqrt(h)(K^ij−K h^ij), contracted with
δh_xx=2sqrt(h_xx)δsqrt(h_xx), eliminates k_x and gives (up to a
common orientation/convention) −YZ(k_y+k_z)=−∂_normal(YZ).
Thus at the upper uniform orbit area A₁, the spatial twice-input Fourier
coefficient of 2log|p(ε)/p(0)|/ε² tends at leading order to that of
log(−|∇A|²) (the norm of the timelike gradient in the Lorentz base).
In the smooth standing-wave metric L^(2)=D+2η uu' cos(2kx), the expected
cosine is −η₁u(η₁)u'(η₁) and sine is zero. The period and base-arclength
marking are as before; uniform background p means a second-order
arclength reparametrization cannot fake this Fourier coefficient.
The independent Bessel boundary enclosure is
   1.06028880881126 < cosine target < 1.06028880881130.

Taking the actual edge midpoint phases, no angular smoothing or added
boundary data, directed evaluation on the six certified coordinate
boxes gives:

| n,M | true canonical cosine response | true canonical sine leakage |
|---|---:|---:|
| 5,3 | (0.56352271,0.56352278) | (−0.05304183,−0.05304177) |
| 7,4 | (0.74601911,0.74601919) | (−0.03902176,−0.03902169) |
| 9,5 | (0.85449617,0.85449626) | (−0.02427220,−0.02427212) |

**Useful separation.** Replacing the variational boundary momentum by
the derivative of the two interpolating widths inside just the last flat
triangle is not interchangeable on these roots. The similarly normalized
one-sided cosines are about −2.89,−8.99,−9.68 and there is visible sine
leakage, rather than an improving matching of the source. That pointwise
surrogate does not even get the sign right here. This does not establish
that its continuum limit fails; it shows why the original boundary
action, not one-sided samples, is the relevant evidence on these meshes.

Files: continuum-regge-gowdy-box-interval.py, six
continuum-regge-gowdy-data-{n}-{M}-{eps}.json (centres and radii; the
interval validator independently recompiles the physical equations),
continuum-regge-gowdy-boundary-momentum.py,
continuum-regge-gowdy-boundary-tide.py, continuum-regge-gowdy-target.py.
Stock Lean ReggeGowdyBoundaryMomentum, compiled source
37d276a26b4a1c9ff526568b461d748dd0513656de252ae374f20c4a4e53e94c,
checks the physical cancellation and harmonic normalization; the
high-dimensional interval checks are external, not kernel-evaluated.
