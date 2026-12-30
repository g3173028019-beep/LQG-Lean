[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical optics of a vacuum true spike: no finite caustic, yet every radial null pencil is crushed

The companion exact nonlinear periodic solution has a localized excess of constraint density whose integral tends to zero. That does *not* make it harmless to a causal observer falling into it. Two real radial null rays ending on the central exceptional orbit instead have a trace-free leading optical tide of eigenvalues ±30/(169 ell²), where ell is their remaining affine parameter. A light pencil emitted at any earlier regular point of either ray has no intervening conjugate point but its area vanishes as ell^(1/13). This is a Tipler-strong null endpoint on those rays. The polarized seed itself has opposite signed principal polarization orientation and a different tidal magnitude 6/(25 ell0²) and area exponent 1/5. Strikingly the coordinate-area-time exponent of both light pencils is t^(1/8): **an areal-time focusing graph alone cannot distinguish the two optical limits**. These are exact reduced Einstein geometries and actual photons with zero conserved Killing momenta; we do not claim arbitrary off-axis null geodesics in all Gowdy solutions or singularity resolution in quantum LQG.

## Every causal approach to this orbit lies deep in the exceptional region

Use the explicit Bessel/I/G/I/G T³ vacuum of continuum-gowdy-spike-sampling.md and its conventions, with old seed F(t)cos x, fixed areal endpoint x=0. Set the harmless constant in lambda0 to zero. A useful exact primitive of its two Einstein constraints is
  lambda0=(t²/2)(F²+F'²)+t F F' cos²x.
Its t derivative is t[F'² cos²x+F² sin²x], its x derivative is -2tFF' cos x sin x using the actual Bessel equation. Thus lambda0=(1/4)log t+1/8+o(1) uniformly on |x|≤t. For the true solution lambda4=lambda0+2log(Q2²+e^-2P2). There Q2=q sin x with q=2t F'→-1, P2=tau-log(2cosh P0), and e^-2P2=t[1+o(1)], also uniformly on this region. Hence
  P4=-(3/2)log t+o(1),  lambda4=(9/4)log t+1/8+o(1).
The normalizations above fix the displayed constants (rescaling the base metric changes the affine-time constant, not the powers or the tidal numbers).

Every future- or past-directed causal curve has |dx/dt|≤1 because the two-orbit metric is positive and the base is conformal to -dt²+dx². On the unwrapped angular chart, any such curve terminating at x=0 when t↓0 satisfies |x(t)|≤t. Consequently the radar-accessible region is parametrically narrower than the sqrt(t) spatial spike width and its shape speed tends to the exceptional 3/2, not the off-center 1/2. This is not the assertion that every timelike curve with initial x close to zero terminates on the exceptional orbit. The physical proper size of the sampled layer can be compared on the actual t-slice: for fixed s>0,
  integral_0^(s sqrt(t)) sqrt(g_xx) dx ~ e^(1/32)t^(13/16) integral_0^s sqrt(1+y²) dy,
since sqrt(g4_xx)=sqrt(g0_xx)*sqrt(Q2²+e^-2P2). The proper radius of the slice interval 0≤x≤t is instead ~e^(1/32)t^(21/16). Their ratio grows as t^-1/2. Thus a grid can miss the spike even as causal trajectories *ending there* cannot miss it.

For precision on the two radial null rays x=±t, the Killing momenta are zero, so they remain at constant y,z and follow the conformal-base null lines exactly. Remove the limiting constant of Q4 by a single local shear of the two transverse coordinates. In fact at x=0 one may take
  Q4(t,0)=2t²F+4tF'+2,
whose derivative is t q(t); it tends to zero. The exact quadratures say
  (Q4)_x=-(1-r²)(Q2)_tau-2Q2(P2)_tau,
  (Q4)_t=t[(1-r²)(Q2)_x+2Q2(P2)_x],   r=e^P2 Q2.
On |x|≤t they give (Q4)_x=O(|x|), (Q4)_t=O(t), Q4=O(t²+x²). Along x=±t also t dQ4/dt=O(t²), and repeated logarithmic derivatives obey the same estimate up to vanishing Bessel log corrections. Errors in the preceding P4 and lambda4 power laws on these two lines are O(t(1+|log t|)^C), with the same type of bounds for two logarithmic derivatives: expand log(2cosh P0)=P0+log(1+e^-2P0) and log(1+r²), using e^-2P0 and r² both O(t) there. This derivative control is needed to infer tides instead of only screen lengths.

## Actual null affine parameter and parallel-screen tidal field

On either base null line choose affine normalization d ell/dt=A(t)=t^-1/2 e^(lambda4(t,±t)/2), ell=0 at t=0. Indeed in null base coordinates the nonzero tangent is proportional to the inverse conformal factor. There are no Christoffel sources for y,z when their momenta are zero. The earlier angular reading did not measure this affine clock. Here
   ell~(8/13)e^(1/16)t^(13/8);
in the seed, ell0~(8/5)e^(1/16)t^(5/8).
Both are finite even while the curvature grows.

The two commuting Killing separation fields are transverse Jacobi fields on the ray. Their actual 2x2 positive-definite screen Gram is
 G=t [[e^P, e^P Q],[e^P Q,e^-P+e^P Q²]],
after the constant shear. This is equivalently the Rosen screen metric in the Penrose limit; no effective photon speed or averaged Ricci focusing law is assumed. Put b=sqrt(t e^P), c=sqrt(t e^-P). The upper triangular factors E=[[b,bQ],[0,c]] satisfy E^T E=G. A time-dependent rotation to a parallel transverse frame removes the antisymmetric part of E' E^-1, whose only magnitude is |e^P Q'|/2, prime affine. Since ell e^P dQ/dell=O(t^1/2), that rotation has a finite limit and its logarithmic derivative tends to zero like a positive power; one further logarithmic derivative also tends to zero by the explicit quadratures. Thus there is an actual constant limiting orientation for the two tidal eigenvectors. In that basis
  b~const ell^(-2/13),   c~const ell^(10/13).
With the optical convention X''=A_opt X, A_opt=E_parallel'' E_parallel^-1, the previous log-derivative estimates give
  ell² A_opt → diag(30/169,-30/169)
up to constant transverse orthogonal conjugation. The antisymmetric and off-diagonal corrections vanish at this scale, not because Q was set to zero on a nonpolarized spacetime. In the seed Q is constant, b~ell0^(2/5), c~ell0^(6/5), and the corresponding limit is diag(-6/25,6/25). Both are trace-free as required by actual Ricci-flatness: the focusing here is tidal shear, not an inserted null-matter shell.

## A light pencil from a point is not the pair of Killing rods

The simple area of the Killing separation rods is sqrt(det G)=t. They do not satisfy the *point-emission* initial condition: the two proper Jacobi fields for the observed pencil vanish at its emitter ell_* >0 and have independent screen derivatives there. To compute them use the exact transverse momentum law p_A=G_AB dY^B/dell. Around a zero-Killing-momentum ray, transverse momenta are first-order constants and the base Hamilton equations change only at second order in those momenta. The transverse displacement of a linearized point-emitted ray is therefore the constant perturbed covector multiplied by integral_{ell_*}^ell G^-1 dell'. It follows that for an initially unit solid-angle pencil in a parallel screen,
  area(ell)=t(ell) t(ell_*) det[integral_ell^ell_* G^-1 dell'] .
Other nondegenerate initial cross sections in direction space multiply this by their fixed positive determinant. The integral is positive definite at every 0<ell<ell_*, hence no conjugate point precedes the areal endpoint.

Along the spike, (G^-1)_zz~t^-5/2, (G^-1)_yy=O(t^1/2), and (G^-1)_yz=O(t^-1/2) after the stated constant shear; d ell/dt~e^(1/16) t^(5/8). Consequently the integrated zz component diverges as (8/7)e^(1/16)t^(-7/8), the integrated yy component has a finite **strictly positive** limit, and the mixed integral remains bounded. The determinant has that same power with positive coefficient. On the seed the inverse yy,zz scale as t^-1/2,t^-3/2, respectively, and d ell0/dt~e^(1/16) t^-3/8. The yy integral remains finite (the integrand t^-7/8 is integrable), while again zz has *exactly* the t^-7/8 divergent primitive. Therefore
   area_spike ~ C_* t^(1/8) ~ C'_* ell^(1/13),
   area_seed  ~ C_0 t^(1/8) ~ C'_0 ell0^(1/5),
with nonzero positive constants depending on the emitter and affine normalization. In particular **all** independent transverse Jacobi pairs from any regular point on the two specified radial rays crush to zero area; changing the pair only multiplies its determinant. This is the null Tipler criterion on these finite-affine-incomplete rays. At fixed t, the common power is not evidence the geometries have the same curvature. More generally the algebra behind the coincidence for velocity v and 2-v is that the areal-area exponent is (v-1)²/2 when the low inverse-screen integral is finite and the high one divergent; the affine exponent is instead (v-1)²/(v²+1). Only the specific vacuum solutions and the proved ranges above are used here.

The short Lean leaf checks the exact constraint and Q primitives using the Bessel ODE, determinant shear invariance, true affine screen tidal values and both integrated area powers. The actual geodesic, parallel-screen and integral estimates are analytic. No full build or claim of spin-foam singularity resolution.
