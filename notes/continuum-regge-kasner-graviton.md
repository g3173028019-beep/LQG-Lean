[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A physical, spatially varying vacuum graviton on curved compact Regge–Kasner

**Result.** Let the three marked axes of a unit-coordinate-period torus
have continuum circumferences X=T^(−1/3), Y=Z=S=T^(2/3) on any compact
interval of proper time T>0. On a tower of *actual, nonlinear, pure-vacuum
four-dimensional simplicial Regge solutions* there are nonzero, fixed
comoving wave-number plus-polarized solutions of **every independently
varied edge equation linearized at those solutions**. The measured field
is the half-log ratio of the two transverse gravitational circumferences,
not matter on a fixed metric. For k=2πm≠0 both true lattice initial-value
solutions converge to the real J₀,Y₀ pair at argument 3|k|T^(4/3)/4.
Their actual finite time symplectic pairing is conserved and approaches
a nonzero four-dimensional gravitational pairing. The approximation
described here refines the two symmetry directions faster than the
time/propagation plane. Fixed physical periods do not shrink.

Only one polarization about the physical transverse-isotropic branch
and each fixed Fourier mode (or fixed finite superposition) are treated.
No finite-amplitude inhomogeneous evolution, general momentum direction,
uniform UV stability, isotropic mesh theorem or EPRL propagation is implied.
For the independent continuum polarized T³ vacuum equations compare
[C. G. Torre, gr-qc/0206083v2, §II](https://arxiv.org/abs/gr-qc/0206083v2).
The original-edge reduction and estimates below are analytic, not
claimed as an end-to-end Lean proof.

## A class of genuine four-dimensional lengths closed under the variation

Split each true 1+1 base trapezoid into triangles T. Over each base
triangle, in flat Minkowski base×R², take the 12 corners
(b_i,±Y_i/(2N),±Z_i/(2N)), with Y,Z positive and interpolated affinely
over the triangle. The resulting convex four-cell has planar facets,
base triangles, rectangular fiber hinges, and mixed edge×fiber
isosceles trapezoids. Periodically glue N cells along each fiber.
Pull the cells by the compatible ordinal on their vertices, giving
12 actual four-simplices per base triangle. On the homogeneous background
these are the same 24 staircase simplices per original rectangular prism
as in continuum-regge-kasner-all-original-edges.md.

For arbitrary nearby Y,Z and base edge lengths, every *extra* independent
diagonal has zero original field row throughout this class: nonplanar-
hinge-free diagonals get no curvature, and each mixed quadrilateral is
an intrinsic isosceles trapezoid. The right/oblique and spacelike/timelike
cases all cancel: if L,U are widths, the squared diagonal d minus the
squared side m equals LU, A_±=H(L,U)/2, and the two proper-area gradients
are opposite, including the same causal sign. The original-edge proof
cited above applies also to a triangle rather than a quadrilateral base.
The remaining primitive edges are base links and transverse rods; fiber
translations act transitively on each of their orbits. Varying a base
squared length changes the corresponding primitive original squared link
with derivative one, since that link is the base square plus the two
squared half-width changes. Only after eliminating these rows does one
vary each original transverse rod. The resulting triangular Jacobian is
invertible. Thus solving the reduced equations is sufficient for *each*
of the independent original rows, even before taking any limit.

Take n cells along the propagation axis, initial central time step ε/n
with ε fixed and small, and N in the transverse directions. The exact
homogeneous constrained branch extends to these unequal spacings:
the finite slab Lagrangian in continuum-kasner-discrete.md replaces
4n² F(v_j/2n,v_k/2n) by 4n_j n_k F(v_j/2n_j,v_k/2n_k). Its analytic
extension depends regularly on **each** n_j^(−2), as follows term by
term from the odd-in-each-wall-slope formula for F. Its regular
velocity Hessian and strictly positive time-matching coefficient on the
nonflat Kasner orbit are unchanged in the joint limit. The previous
compact-tube IFT, exact lapse propagation and midpoint estimates apply
uniformly. Calibrate the unique-axis momentum, whose lapse derivative
does not vanish, preserving Y=Z exactly. On the actual clock, all
positions/momenta are O(n⁻²+N⁻²) close; h_r≍n⁻¹ and |h_r−h_(r−1)|=O(h_r²).
For N=n³ the 4-simplices are anisotropic. In each of the two small
fiber directions rescale the local basis itself: fiber-only disjoint
increments have strictly positive Gram after normalization; the leading
Gram of remaining edge blocks is either a non-null base edge or the
full base triangle. Tiny transverse slopes perturb these nonsingular
blocks. This keeps all faces away from accidental nulls in the
appropriate anisotropic units; uniform four-dimensional fatness is not
assumed. The base triangles have uniformly regular 1+1 aspect ratio.

At Y=Z all the base rows and the sum of transverse rows are even under
fiber exchange. The odd field δY=f, δZ=−f solves exactly the linearized
even equations for *any* f. Differentiating the identically zero added
diagonal equations proves those raw rows vanish as well (not just their
projection). The only remaining equation is the odd spatial-rod
equation: the true restricted gravitational Hessian in f. This is more
than substituting a gauge-fixed scalar action into unrelated length rows.

## Deriving the odd Hessian from actual four-dimensional hinge holonomies

Use signature (−,+) on a base triangle T, area A_T, and work with
dimensionless Regge action S_R=Σ A_f δ_f before the 1/(8πG) prefactor.
The intrinsic time-boundary term does not affect interior variations.
The full action has three types of contributions:

* A fiber rectangle at vertex i has normal plane the original base
  plane and fixed edge-wall normals from the corresponding base edges.
  Including the N² copies gives exactly δ_B(i) Y_i Z_i, where δ_B is
  the base boost defect. No sampling of base scalar curvature.
* At a base triangle the two wall normals, before normalization, are
  (−a,e_y) and (−b,e_z), with a=∇Y/(2N), b=∇Z/(2N). The corrected
  timelike area is A_T√D for D=(1+a²)(1+b²)−(a·b)². Four identical
  corner angles give the rotation −4 atan[(a·b)/√D]. Thus its replicated
  full action is −A_T ∇Y·∇Z + O(A_T/N⁴) with bounded two gradient
  derivatives of the remainder on any bounded-gradient set.
* For a mixed hinge e×Y the unit normal to the original base edge e
  pointing *out* of T is n, ε_e=n²=±1, tangent u²=−ε_e, base length ℓ.
  Put R²=1−ε_e[dZ(u)/(2N)]². The primary mixed trapezoid area times its
  two equal signed corner-angle shifts on this side of e, after N²
  replication, is exactly
      2N ε_e ℓ Ybar_e R Φ_ε( dZ(n)/(2NR) ),
  where Φ_+=atan and Φ_−=atanh. This follows from the 4D normalized
  scalar product of (n,0,0) with the z-wall normal above: use circular
  angle for spacelike n and rapidity for timelike n. For an outgoing
  past timelike normal, this sign reproduces +2 atanh(b_future) at a
  spacelike time joint. Include the corresponding e×Z contribution.
  Its leading term is ε_e ℓ Ybar_e dZ(n), with remainder O(ℓ/N²)
  also after up to two derivatives in the gradient/field variables.

Summing the leading mixed terms on T gives *twice* A_T∇Y·∇Z: the
Lorentzian affine Green identity for Y∇Z and Z∇Y includes precisely
the normal sign ε_e. It follows that, with actual nodal fields and
their piecewise affine gradients,
    S_R = Σ_i δ_B(i)Y_i Z_i + Σ_T A_T ∇Y·∇Z + R_N.
This is an expansion of the true hinges, not the definition of the
lattice action. On the backgrounds above every nodal first derivative
of R_N is O(N⁻²) and every Hessian entry O(n/N²). Indeed an individual
mixed term has length O(1/n), two affine gradient derivatives cost at
most O(n²); base-triangle remainders are smaller. Incidence is uniformly
bounded, the background slopes are uniformly bounded, and base angle
and sign margins are uniform. This estimate is local and independent of
the number of base triangles. All source and Hessian comparisons below
evaluate the *actual finite* stationary background.

## Positive transverse metric measurement, not a putative gauge mode

Let K_ij=Σ_T ∫_T ∇λ_i·∇λ_j, D_ii=δ_B(i), f_i=S_i ψ_i. True background
stationarity under common fiber variations gives (K+D)S=O(N⁻²) at
each interior base vertex. Up to the overall factor −2 the raw odd
Hessian is K+D+O(n/N²). On each edge one has the exact identity
    (s p−t q)²−(s−t)(s p²−t q²)=s t(p−q)².
Since K1=0, it expresses fᵀ(K+D)f as
Σ_{i<j}(−K_ij) S_iS_j(ψ_i−ψ_j)² plus the diagonal residual
Σ_i S_i[(K+D)S]_i ψ_i². Thus the *true finite wave equations* differ
entrywise by O(n/N²) from the weighted nearest-neighbor wave form.

The weights are read from the two actual 1+1 triangles of one trapezoid,
not a chosen square-grid stencil. Let its bottom/top original widths be
L,U and its central proper height h. With weight −K_ij=2∂Area/∂s_ij
the bottom, top, either strut, and common diagonal give respectively
 (4h²+L²−U²)/(8hL), (4h²+U²−L²)/(8hU), −(L+U)/(4h), 0.
The sign of an individual horizontal half-weight need not be positive.
Cancellation on the full base diagonal follows from the unapproximated
two original area gradients. Set L_r=X_r/n, with S_r constant along x.
For the periodic Fourier mode k=2πm at time r let u_r be its ψ amplitude.
The comparison equation is exactly
 a_r(u_(r+1)−u_r) = a_(r−1)(u_r−u_(r−1)) − 4 sin²(k/2n) b_r u_r,
where
 a_r=(L_r+L_(r+1)) S_r S_(r+1)/(2h_r),
 b_r=S_r²[ (4h_−²+L_r²−L_(r−1)²)/(8h_− L_r)
          +(4h_+²+L_r²−L_(r+1)²)/(8h_+ L_r) ].
For the *exact* finite action, the O(n/N²) local corrections couple
at most adjacent time levels and a bounded number of x neighbors; they
are bounded by that constant in each fixed Fourier mode. The nearest-
time coefficient a_r is uniformly separated from zero, so even the
true corrected scalar row determines u_(r+1) uniquely. This constructs
actual linearized original-edge solutions at finite n,N, not mere
residuals evaluated on a continuum plane wave.

## Convergence and gravity symplectic flux

Normalize staggered momentum w_(r+1/2)=n a_r(u_(r+1)−u_r).
The first update is u_(r+1)−u_r=h_r w_(r+1/2)/(Xbar_r S_r S_(r+1)).
On the actual adaptive nodes the denominator equals X S² at the
midpoint up to O(n⁻²). In the momentum step,
 n 4sin²(k/2n)b_r =
 k²(S_r²/X_r)[(h_++h_−)/2+O(h_r n⁻²)] + O(h_r n⁻²).
For the signed difference-of-widths terms in b_r, factor 1/n² and use
adjacent chord velocities of X differing by O(h_r), which follows from
the same smooth endpoint Legendre map as in continuum-kasner-holonomy.md.
Actual successive h differ by O(h_r²), so the midpoint of the two
staggered flux times differs from the joining node by only O(h_r²).
Consequently exact continuum data of (XS² u')'+k²(S²/X)u=0 inserted
in these two updates have defects O(h_r³+h_r n⁻²) in the *staggered
first-order variables*. No unjustified differentiation of position errors
at consecutive mesh times is used. Start with calibrated u and w.

In those same variables, the true Hessian correction adds at most
C n²/N² times the local state norm per step. Eliminate u_(r+1) using
the nonzero coefficient; the perturbative bound stays of that order.
For N≥n^(3/2) the norm growth is at most 1+C/n on compact time and
there are O(n) steps. Discrete Grönwall therefore gives an error
O(n⁻²+n³/N²), in both physical gravitational amplitude and its staggered
momentum for each fixed k. Thus N=n³, for example, suffices for O(n⁻²)
on a fixed interval. This over-resolves the transverse directions to
control the original, not symmetry-restored, four-dimensional regulator;
no isotropic N=n extrapolation is inferred.

For the chosen background XS²=T, S²/X=T^(5/3). Setting
z=3|k|T^(4/3)/4 gives the ordinary order-zero Bessel equation, so both
J₀(z) and Y₀(z) propagate. The observable is δ[log(Y/Z)/2]=ψ on
marked physical cycles. It also has a genuine nonzero canonical norm
pairing: symmetry of the original time-nearest Hessian gives exactly
conserved bilinear flux across any finite time slice (subtract the two
Jacobi recurrences, sum over periodic space). Up to orientation, with
S_phys=S_R/(8πG) its limit is (4πG)⁻¹∫XS²(ψ₁ψ̇₂−ψ₂ψ̇₁)dx.
To see convergence, cross-time correction per row is O(n/N²) and the
n-site sum costs at most O(n²/N²); the principal part converges by
the staggered momentum estimate. For two real spatial modes cos(kx)
with J₀ and Y₀, W_z=2/(πz), T dz/dT=4z/3, and unit spatial period
give |Ω|=1/(3π²G). This rules out a mere coordinate variation with
zero presymplectic flux in this marked sector.

## Receipts

continuum-regge-kasner-graviton.py independently obtains the actual 4D
outward normals and proper areas from a 12-vertex four-cell; it
differentiates the full angular piece, not the affine replacement.
The direct anisotropic fixture approaches its separate 2D quadratic
coefficient 0.00028915384615 with two successive error ratios 4.00081
and 4.00020. These floating values are illustrative, not rigorous error
certificates. Two additional triangles with rational Minkowski vertices
give exact bottom, top, strut and diagonal weights 13/44,−1/12,−2,0
by computing the raw inverse-Gram stiffness. The transformed quadratic
is checked independently as exactly −29281247/3234000. These local
fixtures are not claimed to be a full finite numerical evolution.
Fresh stock Lean 4.37.1 ReggeKasnerGraviton, compiled source SHA256
49361103c8c980991c839f5fae811e7dd4aa9e06310b740b2defb3c7355147e8,
checks the general ground-state algebra, physical weights, conserved
recurrence pairing and Bessel flux normalization. Physical geometry,
analytic estimates and mode lift are not end-to-end kernel verified.
