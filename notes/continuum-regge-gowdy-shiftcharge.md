[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Where the compact gravitational momentum constraint lives in the finite original Regge equations

A real traveling vacuum Jacobi wave on the curved LRS compact torus has
nonzero signed total momentum J; in smooth polarized Gowdy vacuum the
momentum constraint cannot be integrated periodically at second order.
The actual independently varied Regge system does **not** have an exact
continuous translation constraint at each finite n. We can now exhibit
precisely how its regular limit detects the missing constraint: the
forced mean oblique-link response grows as n^2 times that physical
charge. A single balanced standing mode has no such divergence in
this coordinate. The obstruction is in the marked physical
perturbation theory of the original lattice, not just a separately
imposed continuum equation.

Use n cells in each torus direction, d=1/n, nonflat homogeneous regular
backgrounds, equal-order central time steps on a fixed compact interval.
All definitions of original squared base strut m, oblique square D and
independent departure y=D-(m+L U) are those in
continuum-regge-gowdy-mean-adjoint.md; these are n-rescaled cell
lengths, not a length in a shrinking coordinate convention.
L=l-cz, U=l+cz, c=n Delta T, b=(S_+-S_-)/(2c), z=-rho b, where
rho -> -dot(X)/dot(S)=X/(2S). The marked infinitesimal shear is
G=y/(2lc). At a rectangular central cell its variation is the
orthonormal base metric component g_tx. Its coefficient is reconstructible
from original corner lengths, rod changes and proper central height;
it is not measured by arbitrarily shifting the wave phase.

## Exact shape susceptibility and source carried by the wave

At all finite time levels, in the complete spatial-mean even system
the y row decouples from the other homogeneous Jacobi coordinates.
The proper base clock has zero first y derivative. The previous
true angular computation gives its per-cell stiffness
 K=-rho b^4/(S c)+O(b^6)
with strictly negative leading sign. Thus for any fixed-momentum
odd wave the genuinely solved second-order mean shape is exactly
 [eps^2]y=-f_y/K,
where f_y is the spatially averaged eps^2 coefficient of the original
oblique Schlaefli equation on the physical fixed-area contrast path.
It is not a norm estimate on an arbitrary inverse.

The following direct principal-shape identity fixes its normalization.
For the two base triangles let P measure either L or U. Their timelike
proper areas are H=Pc/2, with general H(x,m,D)=
sqrt(x^2+m^2+D^2-2xm-2xD-2mD)/4 (x=P^2).
On the true rectangular sheet direct differentiation gives
 H_(xD)= -l(1-z^2)/(8P^2 c), 
 sum H_(mD)= -l(1-z^2)/(4LUc),  sum H_(DD)=+l(1-z^2)/(4LUc).
For example at P=l+sigma c z the first area derivatives are
H_D=-sigma z/4, H_x=(c+sigma l z)/(4P), H_m=-l/(4c).
These formulas follow before making a flat-square limit.
The fixed-log-contrast quadratic action of the leading affine
two-dimensional stiffness is exactly minus twice each true area
derivative times its transverse endpoint product and squared
contrast difference. Put psi_i^- = Re(F exp(iqi)),
psi_i^+ = Re(G1 exp(iqi)), q=k/n, lambda=4sin^2(q/2); the
spatially averaged original proper-area contribution is **exactly**
 f_y,pr = l(1-z^2)/(8c) * [
   lambda |S_- F/L - S_+ G1/U|^2
   - (4 S_- S_+/(L U)) sin(q) Im(G1 conj(F)) ].
Indeed mean horizontal differences squared are lambda |F|^2/2 and
lambda |G1|^2/2, strut ones |G1-F|^2/2 and oblique ones
|exp(iq)G1-F|^2/2. The two phase quadratures are not interchangeable:
the first term is O(d^4) for a smoothly propagating fixed mode, the
second is the true oriented momentum.

The original four-dimensional mixed wall terms do not change this at
order d^2. More precisely their paired remainder is O(d^4) per
normalized base cell in this smooth fixed-mode calculation. Before
pairing, each angular remainder is O(d^3), also after the y derivative:
in physical units the variation of the in-triangle metric and gradient
is bounded, and so are first physical wave gradients. Under point
inversion through the common diagonal midpoint the lower and upper
triangles in a frozen rectangular cell, with the same frozen scalar
values and gradients, are opposite. The mixed remainder is a wall
length times a width times P(g_t,g_normal), with P odd under simultaneous
reversal of its two gradient projections. The derivative in y is the
same constant shear in these inverted charts, so this leading remainder
and both its fiber-contrast derivatives cancel pairwise across all
three edges. On the actual trapezoid the normalized opposite shapes,
and their y derivatives, differ by O(d); the physical gradients of
the fixed-k wave differ by O(d) as well by its true two-step evolution
and smooth initial data. Compact causal margins bound the differentiated
remainder uniformly. This leaves O(d^4); the area-corner Taylor
remainder per cell is already O(d^6). Fiber-rectangle curvature
drops out identically because the fixed nodal product is S_i^2.
Even the unpaired O(d^3) is enough for the divergent charged case.

In continuum units eta'=1/X with respect to T, and the charge
 J=S^2 integral psi_eta psi_x dx
is independent of T in this polarized vacuum sector. The finite
Jacobi waves and their physical chord gradients converge at fixed k.
The displayed area identity directly gives f_y/d^2 -> -J/X^2.
Since b/d -> dot(S)/2, the original mean equation yields
 lim n^-2 [eps^2]G = -8 S J/(rho X^3 dot(S)^4)
                    = -16 S^2 J/(X^4 dot(S)^4).
This expression is at the physical time of the slab and independent
of its chosen Courant ratio. The averaged part of products from the
other second-order Fourier modes cannot enter the linear mean block.
A regular (uniformly bounded marked second-metric-variation) compact
continuation within this original-edge sector requires J=0. This is not
an assertion that finite-n motion is impossible, that an arbitrary
gauge outside the marked sector has been fixed, or that every zero-J
wave has a fully nonlinear continuum completion on all lattices.

For a single genuine *standing*, phase-calibrated real mode the true
inclined-link time phase increment is O(d^2 |sin q|)=O(d^3), by the
actual odd Hessian (not an imposed reflection of an asymmetric mesh).
In the rotated exact recurrence F and G1 can be chosen real up to
that increment, hence sin(q) Im(G1 conj(F))=O(d^4); the first squared
bracket is already O(d^4). Including the paired angular estimate
gives f_y=O(d^4), hence [eps^2]G=O(1) for this mode. The quartic
softness alone does not produce a false n^2 blow-up for a standing
wave. This last bound is for this mean oblique observable, not all
shape coefficients of the second harmonic.

## An explicit charged wave and independent directed finite check

For X=2 T^(-1/3), S=T^(2/3), eta=3 T^(4/3)/8 take
psi=J0(k eta) cos(kx)+Y0(k eta) sin(kx). The Bessel Wronskian gives
 J=-8k/(3 pi). At k=2 pi this gives, on any fixed regular slab location,
 lim n^-2 [eps^2] G = 27 T^4.
Reversing the sine reverses the sign. These are first-order vacuum
waves that solve the true lattice Jacobi equations after IVP propagation;
the divergence is the *result of* imposing the true second-order
mean equations, not a continuum ansatz's unacceptable residual.

For an independent finite local witness at T=1 take c=3/4, b=1/(3n),
z=-b, S=1, l=2; the original strut equation is exactly satisfied for
every n, not just asymptotically, and both outer marked levels of the
one-slab box carry their independently evaluated exact Bessel data.
There are no interior transverse rods in that box. Direct differentiation
of the complete circular and mixed Schlaefli terms (not the leading
stiffness above) gives for [eps^2]G/n^2:
  n=17:26.61806; 33:26.89822; 65:26.97374; 129:26.99333.
For the same cosine data without its independent sine quadrature the
values are 0.34263,0.09188,0.02375,0.00603. The single n=129 charged
test is independently enclosed in (26.993330066,26.993330069) by
outward intervals on Bessel series and raw eps^2 angular jets. These
slab checks are not whole high-resolution nonlinear spacetime solves.
Files continuum-regge-gowdy-shiftcharge.py, continuum-regge-gowdy-shift-enclosure.py,
and stock Lean ReggeGowdyShiftCharge source
6b343448706c863cd787e49d7876cba29f1786f3a79a4975839e716da5519e69.
The separated area and charge algebra is kernel checked, not the
entire curvature/regularity and asymptotic analysis.
