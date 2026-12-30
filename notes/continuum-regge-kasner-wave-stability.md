[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Equal spacetime refinement and unfiltered stability of the physical Kasner + wave

This removes the anisotropic N=n³ condition in
continuum-regge-kasner-graviton.md. **Take n cells along each of all
three compact physical axes, and actual proper time steps h≍ε/n
with ε fixed below a uniform CFL bound.** For the independent edge
Hessian on the *actual curved vacuum Kasner branch*, each fixed
longitudinal Fourier mode in the genuine gravitational plus sector
converges in amplitude and velocity with O(n⁻²) accuracy, and the
entire longitudinal lattice spectrum (including Nyquist) is uniformly
energy-stable on compact regular time. Consequently full smooth
periodic initial profiles converge strongly in the physical discrete
H¹×L² norm, not just isolated, prefiltered wavelengths. This is within
the transversely translation-invariant + sector. No nonlinear stability,
cross polarization, three-directional wave-vectors, near-singularity
bound or passage from a quantum amplitude is derived.

## An exact finite metric Jacobi field removes the potential

At physical t₀ vary the transverse marking of the continuum data by
Y→e^μY, Z→e^(−μ)Z, at the same x data and clock. Construct all the
nearby exact finite *fully constrained* homogeneous trajectories by the
same analytic endpoint/strut algorithm, calibrating only the x momentum.
Exchange of y,z interchanges μ and −μ; all clocks, x data and transverse
sum are thus even. Differentiating at zero gives the exact finite
homogeneous Jacobi field s_r=∂_μY_r|₀=−∂_μZ_r|₀. Both it and its chord
velocity differ from S_r and its chord velocity by O(n⁻²) on the
compact interval. To see the derivative control directly, the odd tangent
has **zero clock variation** at μ=0. Differentiate the fixed-step
implicit midpoint Hamiltonian map and its endpoint velocity on the same
actual adaptive grid. The smooth compact-tube Lagrangian and its
derivatives differ from the continuum ones by O(n⁻²); the differentiated
initial calibration differs by O(n⁻²+h₀²), and the tangent step has
uniform local error O(h³+h n⁻²) and growth ≤1+Ch. This is the ordinary
variational midpoint argument, not differentiation of a bare unknown
error. The continuum marking tangent equals S and its velocity;
the same endpoint formula also controls chord velocities to that order.
In particular s_r is bounded away from zero, and
χ_r=s_r/S_r=1+O(n⁻²), (χ_(r+1)−χ_r)/h_r=O(n⁻²).

For the **actual** real symmetric odd Hessian H in f, Hs=0 at every
interior base node. The exact ground-state identity now makes its
quadratic expression in u=f/s a pure edge-difference form with weights
−H_ij s_i s_j (discarding fixed boundary diagonals and the previously
specified common normalization). No weakly estimated mass is left
to accumulate over n steps. The physical measurement is still
f/S=χu, not a redefined continuum quantity.

## Why O(n/N²) off-diagonal entries improve to O(1/N²)

Write d=1/n, initially keep transverse N in the exact angular formulas.
On a base triangle the dangerous part from each mixed hinge is
 ℓ Ybar P_ε(g_t,g_n),   P_ε=2Nε R Φ_ε(g_n/(2NR))−εg_n,
where g_t=dZ(u),g_n=dZ(n_out). Crucially P(−g_t,−g_n)=−P(g_t,g_n);
its first three gradient derivatives, as well as P, are O(N⁻²) on the
background compact tube. The exact base-triangle error contributes
only O(N⁻⁴) to any mixed nodal Hessian. In a mixed hinge, terms with
one gradient derivative cost O(N⁻²) already. Only two derivatives both
falling on P could cost O(d⁻¹N⁻²).

Every *off-diagonal* nodal matrix entry belongs to the two base
triangles sharing that edge, or is identically zero if there is no
such edge. For a frozen local rectangular 1+1 grid, inversion in the
midpoint of the common edge takes one marked triangle exactly to the
other, interchanging the two test vertices. Pair all their three
outward edges, including non-common ones. Holding background S and
its physical gradient frozen, the unit tangent and outward normal
reverse, so g→−g. Test nodal gradients reverse as physical vectors too:
their normal/tangent components are unchanged with the two vertices
interchanged. Since D²P is odd and symmetric, the two leading bilinears
 ℓ S D²P(g)[Dλ_i,Dλ_j] add to *zero*. Tangent orientation can be chosen
coherently for this pairing since P is even in g_t. This is an exact
parity identity at finite N, not just a cancellation of its cubic Taylor
coefficient.

For the actual trapezoidal grid use a common unfolded normal base
chart around the edge. In d-rescaled coordinates the shapes differ
from the above central pair by O(d): width change per slab O(d²),
adjacent h difference O(d²), and boost across adjacent x-struts O(d).
All three edge classes (horizontal, time, and shared diagonal) have
this property. Normalized shape gradients and normals depend smoothly
on these shapes as their base Gram matrices stay non-null; the two
background physical gradients also differ by O(d) by the endpoint
velocity estimate. The relevant Sbar varies by O(d). Thus a relative
Lipschitz error O(d) applied to the potentially O(d⁻¹N⁻²) pair leaves
O(N⁻²). This proves the required entry bound for every off-diagonal;
no corresponding diagonal estimate is needed because Hs=0 exactly.
With N=n the true edge weights differ from the positive-a / horizontal-b
scheme of the predecessor note by E=O(n⁻²), uniformly on compact time.
The ratios χ also change those weights by at most O(n⁻²).

## Handle the asymmetric spacetime links rather than discarding them

There may be a true cutoff diagonal from (r,i) to (r+1,i+1). Write
w_0,w_1 for these time-layer couplings (straight and inclined) in the
real edge-difference form, W=w_0+w_1 and C(q)=w_0+w_1 exp(iq), where
q=2πm/n and λ=4 sin²(q/2). Here w_0=−a_r+O(E) is negative, uniformly
separated from zero, and |w_1|≤CE. For the exact time action, rotating
the complex Fourier amplitude by the cumulative phases arg(−C(q))
removes the cross-time phase. Its modulus is not approximated:
 W²−|C(q)|² = 2 w_0w_1(1−cos q).
Thus W+|C|=O(E λ), not a potentially dangerous O(E) mass; the phase
per step is O(E|sin q|). The two endpoints contribute the corresponding
λ-scaled diagonal terms to adjacent horizontal coefficients. The
phase-rotated **true finite** recurrence now has exactly real form
 p_r=p_(r−1)−λ β_r(q)u_r,  u_(r+1)=u_r+p_r/α_r(q),
where α_r=|C_r|=a_r+O(E) and β_r(q)=b_r+O(E) uniformly in q;
take the continuous q=0 value. For fixed physical k the aggregate
phase and its physical velocity effect are O(E); the coefficient
errors enter each step of the staggered *physical* (u,np) variables
as O(hE). Combined with the predecessor's paired local consistency
this gives O(n⁻²) error in amplitude and physical momentum at N=n.

## Uniform energy and full longitudinal profiles

For a fixed pair α,β the one-step map preserves exactly
 I_{α,β}(u,p) = |p|²/α + λβ|u|² − (λβ/α) Re(u* p).
Completing the square shows positivity and uniform equivalence to
|p|²+λ|u|² when λβ/α≤4−c and α,β stay in compact positive intervals
(for fixed ε). The true unperturbed b_r≈S²(h₊+h₋)/(2L_r), a_r≈S²L_r/h_r;
choose ε so that max h_r/L_r lies uniformly below 1, strictly. Then
λ≤4 gives this margin for *all modes* and all fine n. The positive
weights vary relatively by O(h_r) across adjacent layers, uniformly
in q: smooth backgrounds + h₊−h₋=O(h²), and even two completely
different O(n⁻²) remainders satisfy this estimate. Thus consecutive
modified energies compare by at most 1+Ch; multiplying over a fixed
proper-time interval gives a grid-independent bound. At q=0 the
additional constant solution and its free momentum are controlled
separately; they are the finite marked homogeneous Jacobi sector.
The physical unrotated time difference differs from the rotated one
by ≤CE√λ |u|, so this stability controls the physical variables also.
In continuum units sum n² I over spatial Fourier coefficients with
the normalized circle norm, including the usual zero-mode position.

Finite Fourier polynomials converge at second order as proved above.
Uniform energy stability, stability of sampling smooth periodic initial
pairs in the discrete energy norm (or energy-stable projection for
H¹×L² data), and density therefore give strong convergence for full
smooth profiles on compact regular time, without filtering the
evolution. No uniform phase-accuracy assertion at the Nyquist mode.
The nonzero J₀/Y₀ gravitational symplectic pairing carries over
to this equal-scale tower: the time off-diagonal corrections enter
the n-site flux by O(nE) at worst, tending to zero (and by less on
fixed real mode pairs); physical phase and momentum converge.

Exact finite rational cross-check: the two actual triangles at the
horizontal and mixed diagonals give opposing leading coefficients
5/7 versus −5/7 and 7/9 versus −7/9, respectively, at temporal
background gradient; all three edge classes yield nonzero opposite
coefficients on a second tilted-gradient fixture. See
continuum-regge-kasner-wave-stability.py. Fresh stock Lean 4.37.1
ReggeKasnerWaveStability checks time-link phase/modulus identity,
central-pair parity and exact energy/CFL square. Compiled source
SHA256 70f5a9032356b22dbd70af2ad86daebb67831c8ad2e5bd8c146d1e334cc48de5.
Remaining curvature geometry and uniform analytic convergence are
not claimed completely formalized in Lean.
