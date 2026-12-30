[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A nonzero curved-box three-graviton work coefficient, with all-refinement control
Rather than adding another probe, vary an independent homogeneous
gravitational shape while propagating the two measured cross-shear
boundary sources. Use the same three-dimensional torus, adaptive
four-dimensional Lorentzian original-length Regge vacua, and genuine
k=2π wave as in continuum-regge-checkerboard-cross-limit.md. At
α>0 close to one set the three initial marked circumferences to
(α^−2,α,α). Their GR histories are (α^−2 T^−1/3,α T^2/3,α T^2/3).
This deformation is traceless: the physical volume T is identically
unchanged. It changes the wavelength relative to the torus, not an
overall integration factor. Endpoints use normalised metric angles
q=δg_xy/(L_x L_y), with the same normalized real standing wave.

Let d_n(α) be the actual mixed two-boundary length-action response,
solving all the original linearized interior equations. Then
 d'_n(1) → (k²/3)∫_[3,3(1.3)^(1/3)] η q_L(η) q_R(η) dη
         = 4.108533921325134… .
Here q_L,q_R are the two original independent order-three Bessel
Dirichlet columns. The sign is strict analytically and already holds on
every sufficiently fine mesh. This is an actual third variation of
vacuum gravity, coupling a physical homogeneous torus shape to two
waves. It is not a solved finite-amplitude wave spacetime.

## What is varied and why the discrete derivative is original
Calibrate the initial equal expanding velocities to
α (2/3)(1+h_0/2)^−1/3 and the contracting velocity to the true
strut equation. Propagate all original homogeneous equations as in
continuum-kasner-discrete.md. Set h₀=.35/n and take M_n nearest
n log(1.3)/.35, independent of α; the limiting proper endpoints are
1 and 1.3 for every α. The causal margins remain uniform near α=1.
At the frozen rectangles Y=Z throughout, so the arbitrary aspect-ratio
calculation in continuum-regge-kasner-cross-frozen.py still applies.

Write g_n(α) for these original squared lengths and U_L,U_R for the two
linear stationary length fields with the marked normalized endpoint lifts.
The exact d_n is I''(g_n)[U_L,U_R]. Taking its derivative gives
 I'''(g_n)[g'_n,U_L,U_R] +
 I''(g_n)[U'_L,U_R]+I''(g_n)[U_L,U'_R].
Interior contributions of the last two terms vanish by the true
linearized equations. Their known boundary lifts are the work needed
to keep the *physical angles*, rather than a particular coordinate
diagonal, fixed. Thus d'_n is measured mixed anisotropic work including
the required boundary conversion. No second-order fill or vertex
gauge has been presumed. Four sign settings cancel any single-boundary
counterterm. If the entire nonlinear solution branch exists with free
original lengths, this is also its mixed shape derivative. We do not
infer existence of that full amplitude branch from this argument.

## Uniform parameter control: limits on the real axis alone are insufficient
The regular constrained initial solution and forward time-step map are
analytic in scaled variables (T,q,p,c=h/d), d=1/n, α. The analytic
factorization h↦h sqrt((U(h)−U(0))/h²) uses its nonzero Kasner value
throughout a compact tube, so the map has the form Y↦Y+dF_d(Y) with
uniform holomorphic bounds there. Grönwall through M_n=O(1/d) steps
gives a complex disk centered at 1, independent of n, in which the
branch stays in the same nondegenerate tube. The midpoint estimates
relative to the exact complex Kasner data at the actual clocks are
still O(d²), by the same local Taylor estimate. At the limit
dc/dT=c/T, with c(1)=.35 for every α (the ratio in the discrete-clock
proof is independent of the constant spatial moduli). Thus
T_{M_n}=1.3+O(d) uniformly and its α derivative tends to zero by
Cauchy. Arbitrarily truncating the final time step would be incorrect.

For completeness, the zero-Dirichlet physical Schur form B_n after the
two extra edge types are eliminated is uniformly invertible from mesh
H¹₀ to its dual at real α=1. Otherwise a sequence with H¹ norm one and
residual tending to zero in the dual has mass norm bounded below by
the Gårding estimate. Compactness and the tested smooth rows from the
previous note give a nonzero homogeneous continuum Dirichlet null,
contradicting nonconjugacy. The argument also covers bounded mesh
cardinalities after discarding the finite initial set.

B_n(α) is uniformly bounded as an H¹-to-dual form on a fixed complex
disk (also allowing nonzero endpoints). In fact the lifted physical
bulk nearest-neighbor coefficients are bounded; their two opposite
entries differ by O(d) since the frozen cross time kinetic is symmetric.
Bulk row sums and column sums are O(d²) from local smooth-star
consistency on constant angle; at the two ends they are O(d) from the
boundary area/turn bound. These estimates extend on the common
analytic tube by the normal-coordinate estimate and uniformly
nonzero Gram minors of the previous analysis, not by Hermitian
positivity for complex moduli. Summation into a symmetric difference
product, a bounded first-order term and the row sums gives the
required bound, using the endpoint trace estimate. The physical to
auxiliary lifts have O(d) couplings, and the signed auxiliary block
and its inverse remain uniformly bounded. With the 1/d times
unweighted time-sum action, their Schur correction is bounded even
in the mass norm. Equivalently analytic extension pairs +k with −k,
never complex conjugating the shape parameter.

Cauchy's coefficient estimate in the uniform form norms now gives
||B_n(α)−B_n(1)|| ≤ C|α−1| on a smaller disk. The uniform inverse
bound at 1 and the Neumann identity give a still smaller n-independent
disk on which the genuine Dirichlet solves, and the bilinear endpoint
d_n(α), are holomorphic and bounded. A fixed smooth endpoint extension
can be used throughout. For each real α in this disk the earlier
smooth-action consistency and compactness identify its limit with the
Einstein cross-shear action. The identity theorem for normal families
then gives convergence of derivatives on smaller disks, in particular
of the physical work at α=1. This controls an actual third variation;
sampling a finite set of first-harmonic residuals would not do so.

## Independent continuum normalization, sign and checkpoints
In η=3T^(1/3), the mixed part of the normalized Einstein curvature
action is represented by the bilinear form
 (1/6)∫η [q' r'+(9/η²−k²/α²) q r] dη.
This is the original time kinetic normalization; constant spatial
volume scale has been kept fixed. The angular zero-mode potential
is unchanged since v=−3. The two fields have fixed endpoint data, so
their own variations do no bulk work by their equations. Differentiating
the displayed form gives k²/(3α³)∫η q_L q_R. Separately compute
 d(α)=−1/(6 M12(k/α)),
 M12(s)=(π/2)[J₃(sη_i) Y₃(sη_f)−Y₃(sη_i) J₃(sη_f)].
Both methods give d(1)=−3.273450267877106… and d'(1)=+4.108533921325134….
At k=0 there is exactly zero gradient contribution, a useful distinction
from a volume derivative.

For a strict non-numerical sign bound, Dirichlet Poincaré on any
subinterval follows from (η_f/η_i)[k(η_f−η_i)/π]^2<.329 on this box.
Thus neither unit-boundary column can vanish in the interior; both
are positive. Since k²−9/η²>0, each is concave in
x=log(η/η_i)/log(η_f/η_i). Hence q_L≥1−x, q_R≥x, giving the explicit
lower bound d'(1) ≥ k² η_i² log(η_f/η_i)/18 =
(2π²/3) log(13/10). The decimal is a numerical evaluation of an
independently specified Bessel derivative, not its proof of nonzero sign.

One small raw-Hessian cross-check (not a certified interval computation):
n/M=8/6,16/12,24/18; true clock T_f=1.29285851,1.29647856,1.29770310;
symmetric α differences with offsets .0003 give 3.4353574,3.8681076,
3.9741172. Their T_f shape derivatives are about .000350,.000100,.000047.
The sampled M/n=.75 implements the nearby limiting T=exp(.35*.75)
rather than exactly 1.3, so these three numbers are illustrative, not
the sequence defining the stated limiting decimal.
Source continuum-regge-kasner-cross-pressure.py 4819a256…;
ReggeKasnerCrossShapeWork.lean 80964c29…, kernel-checked elemental
volume, pressure, weighted Green and sign-cycle identities. The
analytic estimates above and the continuum comparison are not asserted
to be Lean kernel proofs.
