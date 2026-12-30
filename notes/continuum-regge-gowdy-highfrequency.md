[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine vacuum waves of vanishing amplitude but nonzero circumference backreaction

Take the same original four-dimensional periodic length-Regge action,
curved homogeneous backgrounds and proper base clock as in
continuum-regge-gowdy-mean-adjoint.md. Refine all four directions,
M/n -> sigma>0 with a uniform strict CFL bound, and now send the
positive input standing-wave index m to infinity *as the mesh is
refined*. The marks and physical periods do not shrink. Take n odd
and 1<=m< n/2, so cos(2 pi m i/n) always has normalized square mean
1/2; it is not the self-conjugate Nyquist oscillator. The first-order
metric perturbations converge uniformly to zero under the **same
unit initial physical impulse**, yet the complete homogeneous
second-order metric block has finite strictly positive backreaction.
Both that work and its regulator dependence are computable.

Define eta=S^2/(2 X0 a S0), a=dot(S)_0>0, and g=2 log(S1/S0)/sigma.
In the selected positive-lapse background the limiting physical
time-to-space Courant ratio is c(eta)=g eta<1. If m/n -> rho in [0,1/2],
set s=sin(pi rho), r(eta)=sqrt(1-c(eta)^2 s^2). For the relative
upper circumference coefficient, the actual independent-edge, mean
second-order system gives
  lim [epsilon^2] U/U0 = eta0/(2 r(eta0)) * integral_{eta0}^{eta1} d eta/r(eta).
For rho=0, the resolved high-frequency answer is eta0(eta1-eta0)/2.
For any nonzero fixed fraction of the spatial band, the strictly
positive factor 1/[r(eta0)r(eta)] instead increases this answer even
at vanishing cell size. This is a failure to commute high frequency
and refinement for this **mean nonlinear gravitational observable**
on the original regulator, not a failure of the fixed-smooth-field
Einstein equations. The claim is about the second metric variation,
not fixed-amplitude global nonlinear solutions for all n.

## 1. Actual data and homogeneous adjoint

Prescribe no lower rod contrast. Normalize its true physical incoming
symplectic impulse to the standing cosine with n p_in=S0^2, in the
normalization of continuum-regge-kasner-{wave-stability,fock}.md.
The actual initial proper-conformal forward-difference velocity then
tends to one, since the lower field is zero (no centered-momentum
shift). March the original, unfiltered, all-independent-edge odd
Jacobi equation to the top. Freeze its *marked terminal contrast* as
the order-one boundary value in this experiment at that n,m. Unlike
the fixed-k benchmark, the top amplitude is an output of this IVP,
not set to one at every m; no temporal Dirichlet near-resonance can
artificially amplify the signal. At each finite n the mean even
second-order response is defined directly by its forced equations.
A near-nonlinear family realizing these data, if present, has precisely
this mean coefficient. The prior result proves invertibility of the
complete mean block and gives
 U2/U0 = -Q_a/(Bstar U0),   Bstar U0 -> -2 X0 S0.
No inverse for a high-frequency nonzero-momentum second-order block is
used. Here Q_a is the variation of the original quadratic action under
the homogeneous fixed-U tilt evaluated on the known wave, with nodal
contrast held fixed. This follows directly from the original adjoint
pairing without assuming the time-Dirichlet wave can be differentiated.
No matter or phenomenological stress tensor has been inserted.

On the background the positive-lapse recursion gives
d(log H)/dT=1/Tage, H=Mh, Tage=(2 S0/(3a))(S/S0)^(3/2).
Hence in the fixed index coordinate xi=j/M,
 S(xi)=S0(S1/S0)^xi,  X(xi)=X0 sqrt(S0/S(xi)),  c=(1/sigma)d eta/dxi.
The fixed-rectangular endpoint parametrization is independent of a
in S,X on this sheet, and its lapse is proportional to 1/a. The
small auxiliary volume tilt has nu'->0. The differentiated shooting
estimates in the previous note therefore give uniform at fixed xi:
d_a S,d_a X=o(1), d_a c=-c/a+o(1), with the corresponding bounds
for the normalized chord geometry. These are mesh-adjoint data,
not a presumption that one may vary prescribed durations freely.

## 2. Why the true quadratic action gives a controlled positive work

Use the exact Regge wave coefficients of the preceding two notes:
lambda=4 sin^2(pi m/n), k_hat=n sqrt(lambda), alpha=S^2/c+O(1/n),
beta=S^2 c+O(1/n). A harmless odd-in-q phase of order
n^(-2)|sin q| per layer removes the inclined time link. Write the
resulting real amplitude as u_j, the fixed-area physical contrast
differs by the genuine marked Jacobi ratio chi=1+O(n^-2) and this
rotation. Uniform oscillator energy stability at unit impulse gives
 |u_j|<=C/k_hat,  |u_(j+1)-u_j|<=C/n.
The same bounds hold on physical chords: spatial differences also
are O(1/n); the phase-removal correction per layer is O(n^-3).
In particular the actual gravitational metric perturbation vanishes
uniformly when m->infinity, while its first gradients remain bounded.

On a rectangle of physical longitudinal cell widths L,U and true
central height h the leading temporal weight is (L+U)S_j S_(j+1)/(2h).
The two horizontal edge weights are S_j^2[ h/(2L)+(L^2-U^2)/(8hL)]
and S_(j+1)^2[ h/(2U)+(U^2-L^2)/(8hU)]. Thus taking the fixed-index
a-derivative gives +alpha/a and, for the combined horizontal potential,
-beta/a up to o(1) uniformly. The physical squared time or spatial
differences are O(n^-2), so in the work n times the sum of M cells
these uniform coefficient errors are o(1), even for m proportional to n.
The end half-weights may be replaced by the corresponding whole-node
sum up to O(1/n). This is differentiation of the original angle action:
at fixed log contrast the rectangle-boost term Y_i Z_i is exactly
independent of that contrast; the leading two-dimensional area stiffness
has the exact edge-difference form by the hyperbolic-cosine identity
in continuum-regge-kasner-selfstress.md. On bounded physical first
gradients, each remaining true mixed-hinge term and its homogeneous
derivative have size O(n^-3), hence O(1/n) after the O(n^2) cell sum;
the base-hinge remainders are smaller. This requires no uniform bounds
on second derivatives of a high-frequency wave and no differentiation
of its unknown phase with respect to the background.
Consequently for the real non-self-conjugate standing wave,
 a Q_a = (n/2) sum_j [alpha_j |Delta u_j|^2+lambda beta_j |u_j|^2]+o(1).
The factor 1/2 is the actual spatial square average, not an assumed
time average.

## 3. Energy work survives dephasing; the cutoff correction

Put b=lambda beta, Z=sqrt(alpha b-b^2/4)>0. The actual finite
update is p'=p-bu, u'=u+p'/alpha. The frozen normal variables are
sqrt(Z)u and (p-bu/2)/sqrt(Z). Uniform in any partial number of layers,
the elementary nonstationary summation in continuum-regge-kasner-fock.md
gives an off-diagonal amplitude O(1/k_hat): consecutive basis
changes are O(1/n), their differences O(1/n^2), and the strict CFL
gap is |exp(2i theta)-1|>=c0 sqrt(lambda).
So to that relative error the two real normal quadratures rotate with
initial size p0/sqrt(Z0), p0=S0^2/n. On summing against each smooth
bounded weight the same summation-by-parts replaces sine^2, cosine^2
by 1/2 and sine*cosine by zero with error O(1/k_hat+1/n); this is
only a time-integrated assertion, not instantaneous equality. The
actual steps and weights satisfy the uniform first- and second-
difference bounds stated in the Fock note.

The potential average is b p0^2/(2Z0 Z). The outgoing p'=p-bu has
centered part p-bu/2 and displacement -bu/2, so its kinetic work
|p'|^2/alpha has the *same* average b p0^2/(2 Z0 Z), by
 Z+b^2/(4Z)=alpha b/Z.
Treating p as if it were already a centered continuum momentum would
miss this factor. In the limit Z=S^2 sqrt(lambda) r(eta)+o(sqrt(lambda))
and b=lambda S^2 c+o(lambda). Thus the integrated work is
 (n/2) sum b p0^2/(Z0 Z) -> S0^2/(2 r(eta0)) integral d eta/r(eta),
since sum c/n tends to the proper conformal duration and the prior
oscillatory errors tend to zero. Combining with the adjoint yields
the claimed coefficient. For s>0 the integral equals
 [asin(g s eta1)-asin(g s eta0)]/(g s).
For s=0 the independent continuum comparison is immediate: the
physical solution of u''+u'/eta+k^2u=0 with u(eta0)=0,u'(eta0)=1
obeys u=sqrt(eta0/eta) sin(k(eta-eta0))/k+O(k^-2) and
u'=sqrt(eta0/eta)cos(k(eta-eta0))+O(k^-1) on this regular interval.
This follows from the bounded potential 1/(4eta^2) after rescaling
by sqrt(eta) and Duhamel. So the independent GR mean
(1/2)integral eta(u'^2+k^2u^2)d eta tends to eta0(eta1-eta0)/2.
For background on the continuum weak effect see
[Green and Wald, arXiv:1304.2318v2, section III](https://arxiv.org/abs/1304.2318);
the new comparison here is to the independent-edge Regge response,
not an attribution of its lattice factor to that paper.

## 4. Even on a resolved sequence the phase and the energy have different accuracy

Take m/n^(2/3)->gamma>0. Then m/n->0, and the averaged gravitational
backreaction above has its continuum value. But in the actual finite
propagator the accumulated rotation angle lags the continuum optical
phase by
 (2 pi gamma)^3/24 * [ (eta1-eta0) - g^2(eta1^3-eta0^3)/3 ] >0.
Indeed theta_j=2 asin(c_j sin(q/2))+O(q/n) with q=2 pi m/n; the
small oscillator-frame phase has order q/n per layer and the physical
inclined-link phase is smaller. Expanding
2 asin(c sin(q/2))=cq-c(1-c^2)q^3/24+O(q^5);
M q^5->0 at this scaling. The geometry/shooting quadrature error
in k sum Delta eta is O(k/n)=o(1), and summing the cubic term gives
the stated value using sigma integral c^3 dxi=integral c^2 d eta.
The continuum potential only changes its optical phase by O(1/k).
This distinction does not rely on a measured pointwise sine taking
some prescribed value at the endpoint.

Concrete original boundary experiment X0=2, S0=1, T=1 to 3/2, a=2/3,
and n/M->2 (max c about .6963). Directed analytic target intervals:
* resolved relative mean 0.05041908026929--0.05041908026931;
* at m/n->1/4, 0.05732562131264--0.05732562131267 (+13.70%);
* as m/n->1/2 through non-self-conjugate modes, ratio to resolved
  1.3267602878850--1.3267602878853;
* at gamma=1 the finite phase lag is 1.9163573401332--1.9163573401335
  radians, even though the mean backreaction is already correct.

The reproducible diagnostic in continuum-regge-gowdy-highfrequency.py
also marches the two-triangle geometric principal stiffness on sampled
curved Kasner rectangles. For fixed m/n~1/4, n=4097 and 16385 give
0.05731326 and 0.05732363 against the target 0.05732562. These last
illustrations are not complete nonlinear solves; the connection to
the true angular Hessian and the nontrivial metric output is analytic
above. Stock Lean ReggeGowdyHighFrequency, source
d47312d9d83250bf4e1fcdf70130b6ccd85ea7fba2f2861178b93d780dd7ff48,
checks the Cayley-oscillator variance equality and phase coefficient,
not the real asymptotic and convergence analysis.
