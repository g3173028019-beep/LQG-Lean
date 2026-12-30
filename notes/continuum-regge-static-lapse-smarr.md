[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From the actual variational lapse to horizon redshift, electric potential and Smarr

The scalar susceptibility of continuum-regge-extremal-throat-response.md
has a gravitational interpretation: for RN the MONOPOLE giving the
physical static Killing lapse is the adjoint of the same conformal
Regge–Maxwell constraint used to solve the metric, with the canonical
density normalization. In particular an imposed *inner boundary* is
not used as the horizon. Solving both finite variational equations
produces a zero-lapse surface in the interior. Its physical normal
redshift gradient, area, and the integral of the actual electric field
recover the separate RN terms in the Smarr charge balance. Comparison
to the established continuum result: [Smarr, PRL 30, 71 (1973)](https://doi.org/10.1103/PhysRevLett.30.71).
This is the explicit time-symmetric conformal constraint/lapse sector;
the unrestricted 4D Regge tensor equations have not been varied here.

## An actual finite multiplier, not inserting a continuum N after the fact

Let E_h(y)=E_Regge+J_Maxwell of the charged-throat note, F_i=∂_i E_h
and H its symmetric Hessian (boundary exterior angles included). The
localized physical Hamiltonian density is C_i=y_i F_i, twice the
variation in f_i=2log y_i. It has the correct physical continuum
density sqrt(g)(R−2|E|²) from the proved expansion; a single physical
lapse rather than a conformal scalar weight multiplies it. Define the
finite Hamiltonian Σ_i N_i C_i with prescribed boundary lapse and y.
Variation in N_i at free vertices gives C_i=0. At these solutions
its independent variation in each interior y_j gives
   0=N_j F_j+Σ_i H_ji(y) y_i N_i = [H(y)(yN)]_j.
Including contributions from prescribed boundary N_i is necessary;
equivalently solve the symmetric Dirichlet equation for w_i=y_iN_i.
Thus strict coercivity of the already solved finite branch provides
a unique lapse for each choice of its boundary values. No equation
for a full unrestricted stationary spacetime is being attributed to
this smaller finite system.

Continuum identification: Δ_g N=y⁻⁵[Δ(yN)−N Δy] in g=y⁴δ. With
4y³Δy=−|L|² and |E|²_g=y⁻⁸|L|², H(y)(yN)=0 tends precisely to
 Δ_g N=|E|²_g N,
the maximal-slicing lapse equation for this time-symmetric purely
electric electrovac, with specified end normalization. In RN its
static solution can be selected without guessing any lapse profile.
Fix M,Q with M>|Q| and B=(M²−Q²)/4. The *exact* continuum family
with all true reference face fluxes held fixed is
 y_τ²=e^{2τ}+M/r+B e^{−2τ}/r².
The nonlinear constraint holds identically: the product of the
constant and inverse-square coefficients is still B. Impose just
the sampled y_τ on the fixed outer/inner boundaries for each actual
finite elliptic problem. Differentiating the actual solved family at
zero gives w_h, as its boundary variation is (1−B/r²)/y. The recovered
limiting lapse is
 w=(1−B/r²)/y,     N=w/y=(r²−B)/(r²+Mr+B),
normalized to +1 at spatial infinity and −1 at the other end.

## Strong control of derivatives at the measured interior horizon

The generic H¹ response from the previous note alone would NOT prove
pointwise existence or surface gravity of a zero-lapse surface. Here
the explicit analytic family gives a uniform parameter derivative of
the nonlinear elliptic estimate. Details: extend τ to a sufficiently
small fixed complex disk centered at zero. On the fixed physical
annulus y_τ is analytic, bounded away from zero, |arg y_τ|<π/16
and its spatial derivatives of every required finite order are
uniformly bounded. The metric/angle star functions and J_h on shapes
with ratios 1+O(h) extend holomorphically, using the branches near the
genuine Euclidean reference shapes and nonzero volume. The same
local Taylor and homogeneity proofs apply with absolute complex norms.
Sampled residual has discrete H⁻¹ norm O(h²) uniformly on that disk:
the analytic y_τ solves the complexified equation by the same rational
identity. At the sampled entries the zero-Dirichlet restricted Hessian
has uniformly bounded inverse from discrete H⁻¹ to H¹. Its Hermitian
real part, tested by complex v and its conjugate, is controlled by
the same edge differences as before (the matrix itself is symmetric);
the leading geometric stiffness is real positive, and the leading
Maxwell potential has Re(6|L|²/y_τ⁴)≥0. Remaining form errors shrink.
Inside a common zero-boundary ball ||e||_1≤Ah², the difference between
that Hessian and the perturbed Hessian has induced norm O_A(sqrt h)
by the earlier uniform site/ratio and row-sum cancellation estimates,
valid also with complex e. Thus with inverse at the sampled point
the Newton fixed-point map
 e ↦ e−H(z)⁻¹ F_free(z+e),   z=(y_τ sampled at the vertices),
is uniformly contractive on this ball. At e=0 its value is O(h²), so choose A
first then h small. The iterates are holomorphic in τ and converge
uniformly in the finite-dimensional energy norm. Their fixed point
agrees at real τ with the genuine local critical branch. Cauchy's
derivative bound therefore gives ||∂_τ e(0)||_1=O(h²), with no
inverse-power loss in h. In contrast, differentiating a bare real
pointwise O(h²) error estimate would be unjustified.

As for the metric, the true w_h nodal error is now O(h^{3/2}) and its
discrete gradient error is O(h^{1/2}). Use the continuous simplex
interpolants N_h=(I_h w_h)/(I_h y_h) to fill from measured vertex
fields. Relative to N the value error is O(h^{3/2}) and the piecewise
gradient error is O(sqrt h), including ordinary smooth interpolation
error. Around r=s=sqrt B>0, N has a strictly positive radial derivative.
Thus for small h each radial line in a fixed isolating collar has
exactly one actual zero r_h(n), with sup|r_h−s|=O(h^{3/2}).
Piecewise W¹,∞ control along rays gives monotonicity and Lipschitz
angle variation |∇_S r_h|=O(sqrt h). This remains valid across
simplex boundaries by continuity and the one-sided gradient bounds.
Therefore the physical area of this ACTUAL redshift-zero surface, a
different finite readout from the preceding area infimum, tends to
4πR_+² with O(h) error, R_+=M+2s. On its portions in open tetrahedra
(or either of the finitely many adjacent traces on a seam) the
physical orthonormal gradient converges uniformly:
  |∇_{g_h}N_h| → κ = y(s)⁻² dN/dr(s) = 2s/R_+².
Indeed dN/dr(s)=2/R_+ and y(s)⁻²=s/R_+. This includes κ=1/(4M)
at Q=0, at the measured lapse normalization. For |Q|=M, by contrast,
N=r/(r+M)>0 at every fixed r>0; on refining before approaching the
end, |∇_g N|=M r/(r+M)³→0. No mesh-uniform crossing is claimed in
the extremal limit.

## Independently measured electric term and mass

The actual face-general field satisfies (E_h)_flat→(Q/(rR)) dr
uniformly cellwise on each fixed annulus; this is the physical
covector g_h E_h from the earlier flux/Gram definition, not a
Euclidean potential discretized separately. Along any fixed radial
direction from the measured zero to r₀>s integrate N_h (E_h)_flat.
Its limit is
 ∫_s^{r₀} N E_flat = Q[1/R_+−1/R(r₀)],
because R=r+M+B/r and N E_flat= Q R'(r)dr/R². Face-tangent
ambiguities have the same limit by the uniform approximation. Sending
r₀ to infinity after convergence on finite annuli gives the actual
potential difference Φ_H=Q/R_+. Enclosed charge is exactly Q on the
finite mesh; independently the length-reconstructed conformal mass
flux at radius r₀ tends to −2r₀² y'(r₀)=(M+2B/r₀)/y(r₀)→M. The area,
normal lapse gradient, potential and mass diagnostics hence satisfy
in their actual limiting normalization
 M=κ A/(4π)+Φ_H Q,       dM=κ dA/(8π)+Φ_H dQ.
For the second identity vary the smooth limiting nonextremal family
and use R_+²+Q²=2MR_+; this is not a claim of an exact unsmoothed
finite-mesh first law. It supplies a static selected bridge rather
than a statistical entropy derivation or Hawking particle calculation.
Stock 0f1e7135 checks the fixed-flux invariant and the independently
measured radius gradient, potential identity, Smarr and first-law
coefficients. Complex variational convergence, surface extraction
and continuum joins are analytic.
