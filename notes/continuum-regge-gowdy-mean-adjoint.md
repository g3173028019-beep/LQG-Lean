[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine order-two vacuum backreaction: the mean converges down the full regular mesh tower

Same fixed macroscopic, compact, nonsingular Kasner/Gowdy boundary experiment,
4D length-Regge action and all independent bulk rows as in
continuum-regge-gowdy-fixed-box.md. No matter field or effective wave stress
is added to this action. For n spatial subdivisions in each direction and
M comparable time slabs, take the regular positive-lapse branch constructed
in continuum-kasner-discrete.md. The claim is **about the quadratic Taylor
coefficient of an observable**, not uniform existence at a fixed nonzero
amplitude or a proof for every Fourier component of the nonlinear metric.

**Result.** The *complete spatial-mean, fiber-exchange-even* order-two
metric equations, including the independent oblique-link variations and
the prescribed proper base clock, have a solution at every sufficiently
fine resolution. Its output is unique in this block. The relative upper
quotient circumference response tends to
(1/2) integral eta (u_eta^2+k^2 u^2) d eta = 3.23147156459917... .
Here k=2 pi, u solves the actual Dirichlet polarized Gowdy wave problem
with lower zero and upper one, and the endpoints are the same two physical
orbit areas on every grid. This is the Green--Wald mean backreaction; it
is not an extrapolation of the 5/3,7/4,9/5 whole nonlinear box solutions.
There is **no claim of uniform inversion of the full 2k block or a
nonzero-amplitude continuum-limit theorem**.

## 1. There really is an extra homogeneous metric row

In one homogeneous slab multiply physical cell lengths by n. Denote the
two averaged quotient/fiber widths by l,s>0, normalized half transverse
change by b=(S_+-S_-)/(2c)>0 and longitudinal change by z=-rho b<0,
where c=n Delta T. Then L=l-cz and Ucell=l+cz are the two measured
longitudinal edges, and the base strut square is m=-c^2+c^2 z^2.
The oblique square D is independent: y=D-D0 with
D0=m+L Ucell=l^2-c^2. On the genuine rectangular homogeneous sheet
(y=0) its original Euler row vanishes *identically*, including off
shell in l,s,c: it is an original diagonal cutting a quadrangle, whose
two subtriangles have opposite D derivatives and the same angle deficit.
Mixed and body supplementary diagonals are dealt with in
continuum-regge-kasner-all-original-edges.md. Thus the y rows have zero
mixed Hessian against every homogeneous rectangular change, not a
presupposed coordinate gauge. Their own block is diagonal in the slab
index. The sum of the two quotient base triangle areas also has zero
first y derivative there.

For clarity, these extra rows do not have an O(1) stiffness. Put
r=sqrt(1-2b^2), v=sqrt(1-b^2-z^2), A=atan(b^2/r), B=atan(bz/v).
The true strut equation is l A/r+2s B/v=0. Direct differentiation of
the assembled squared-oblique-length Schlaefli row gives the per-cell
derivative (the common positive action normalization has been removed)
 
 K_y = [ l(A/r)(1-z^2/r^2)
        -2l b^2 z^2/((1-b^2)r^2) +2s b z/(1-b^2) ]/(L Ucell c).

To reproduce: the squared-oblique derivatives of the two corner base
triangle areas at the rectangular sheet are opposite, of magnitude
|Ucell-L|/(8cr); both true circular angular deficits are 4A. The
second derivatives of their proper areas times the deficit give the
first numerator term; differentiating their two deficits gives the
second. For the two mixed D-times-fiber hinges, the deficits vanish
there but their derivatives do not. Set t0=sqrt(D0+c^2 b^2),
x_pm(D)=(D-m+l_pm^2)/(2l_pm), l_pm=L,Ucell, and h_pm(D) the base
triangle proper heights. The opposing angle pieces are
-2(atanh(w_-)-atanh(w_+)) with w_pm=(cb/h_pm)x_pm/sqrt(D+c^2b^2).
At D0 the derivative is b(Ucell-L)t0/[L Ucell c^2(1-b^2)]; the
summed mixed area derivatives are s/t0. These produce precisely the
last numerator term. The enclosed script differentiates the independently
implemented raw corner row, as well as evaluating this closed form.

Substitution of the strut equation puts the numerator into
 2s[bz/(1-b^2)-B/v]-l z^2[A/r^3+2b^2/((1-b^2)r^2)].
On z=-rho b the numerator is -4s rho^3 b^4+O(b^6);
l=2s rho+O(b^2) and L Ucell c=4s^2 rho^2 c+O(b^2).
Hence K_y=-rho b^4/(s c)+O(b^6), strictly nonzero on this nonflat
regular branch. The expansions are uniform in a compact positive
rho,s,c range, and b is proportional to 1/n throughout the fixed box.
The quartic softness is why a blanket bounded-inverse assertion would
be unsafe.

## 2. A physical, two-parameter homogeneous Jacobi construction

For a calculation of the adjoint only introduce a parameter nu times
the *true base area* V_B=sum h (X_old+X_new)/2 on the rectangular
sheet. No term with nu remains in the physical experiment, where nu=0.
It adds nu X to the normalized homogeneous Lagrangian, retains its
exact affine-position dependence and does not change its velocity
Hessian. Its first y derivative vanishes. On the regular homogeneous
sheet the physical action at s_grid=1/n^2 has exactly the stationary
midpoint and strut recursion of continuum-kasner-discrete.md, including
a simple positive forward step. At s_grid=0 its Lagrangian is
 -X dot(S)^2-2S dot(X)dot(S)+nu X.
With fixed initial S0,X0 and the parameter a=dot(S)_0>0 the continuum
fixed-final-area endpoints satisfy
 dot(S)^2=S0(a^2+nu)/S-nu,
 X(S)=X0 sqrt(S0/S) sqrt(1+nu(S0-S)/(S0 a^2)).
Thus for the same selected final S1>S0, U=X(S1) has U_a=0 at nu=0
but U_nu=U(S0-S1)/(2 S0 a^2) nonzero. There the measured clock is
 C=2V_B/(X0+U)=2X0(S1-S0)/[(X0+U)a], C_a=-C/a.

Why these are legitimate neighbors of the exact finite mesh (needed for
an adjoint, not just continuum data): choose the first step h0=tau/M,
let a label the initial free physical momentum (use the smooth finite
Legendre and exactly constrained O(h0^2+1/n^2) calibration, with the
same continuum label). The remaining initial momentum is fixed by the
simple initial strut constraint. The forward energy-root derivative in
the earlier note has a strictly positive leading coefficient throughout
the compact nonflat background; small nu and a perturbations preserve
it, including one parameter derivative. At fixed step index fraction
xi=j/M the augmented map in (q,p,H=Mh) is Id+F/M+O(M^-2+n^-2/M)
with uniform bounds also on first parameter derivatives; F has dT/dxi=H
and dH/dT=c_*(q,p)H. In physical T the limiting q,p flow is independent
of tau, so the elapsed xi to the chosen S1 is tau^{-1} times the
strictly positive integral of exp(-integral c_* dT)dT. This gives a
nonzero derivative for the S1 shooting condition; fix S_M=S1 by
adjusting tau. C^1 convergence of these finite shooting maps follows by
differentiating the same uniform local estimates and discrete Gronwall.
The finite nu(a) holding U fixed consequently exists and nu'=-U_a/U_nu
tends to zero. At nu=0 fixing C instead gives a simple scalar equation
in a. All rectangular homogeneous Jacobi fields at fixed initial
positions are generated by the one free initial momentum and the
positive initial step: the Legendre maps, initial energy root and every
subsequent nontrivial positive energy root are simple at finite n,M.
S_M=S1 and the clock kill the two kernel vectors. With the diagonal
y block above this proves invertibility for the original *mean, even*
bordered system, not a uniform bound on its inverse.

## 3. A boundary adjoint computes the output without inverting soft modes

Let w be all homogeneous bulk variables and U the longitudinal upper
circumference. Write original action I(w,U), with its fixed-intrinsic
upper and lower boundary terms. On the stationary auxiliary family
of I+nu V_B vary a at fixed U and fixed transverse boundary rods. At
nu=0 put lambda=dw/da and mu=(X0+U)nu'/2. Then
  I_ww lambda + mu C_w = 0,
  Bstar=I_Uw lambda + mu C_U = dP_U/da - nu' C/2,
where P_U=partial_U(I+nu V_B); the last term is because
V_B=(X0+U)C/2. By the C^1 convergence of the true endpoint momentum,
Bstar tends to d(-2S1 dot(S)_1)/da=-2 sqrt(S0 S1), not zero.
A fixed-intrinsic reference term can only add an a-independent
endpoint function to this derivative.

Insert the true, finite, odd Dirichlet Jacobi field (bottom zero, top
cos kx) in logarithmic fiber contrast, Y=S exp(psi), Z=S exp(-psi).
Let Q(a) be the on-shell quadratic wave action. V_B has no psi
dependence in independent base and rod variables. By stationarity of
the first-order wave and fixed contrast endpoints the envelope
derivative is Q'(a)=lambda^T f2, where f2 is the spatially averaged
second-order original edge force; no unknown perturbed solution occurs
on the right. The base clock has no quadratic forcing in this first-order
odd direction. Pair I_ww w2+I_wU U2=-f2 and C_w w2+C_U U2=0 with
(lambda,mu). Symmetry of the genuine action Hessian gives exactly
  U2=-Q'(a)/Bstar.
The normalized average uses the same spatial period and action throughout.
The twice-input spatial harmonic does not enter this zero Fourier
block of the translation-invariant background Hessian. Thus no
unproved invertibility statement for the second harmonic is used.

## 4. Continuum limit of the on-shell work and independent comparison

On the same regular backgrounds the odd finite wave Hessian is the one
in continuum-regge-kasner-wave-stability.md. At this fixed k only a
finite-interval linear two-step initial value system is required. Its
transfer converges to the physical differential equation; the true
continuum Dirichlet determinant at k=2 pi is nonzero, as is certified
by the interval Bessel series in continuum-regge-gowdy-target.py.
For clarity about derivatives in the preceding step: the local
coefficient estimates and inversion-paired triangle cancellation are
uniform on the smooth two-parameter background tube above, also after
one parameter derivative. Pairing triangles gives two shapes differing
by O(d), as do their smooth first parameter derivatives (d=1/n);
individual normalized shapes and their derivatives are bounded with
the causal margins unchanged. The analytic angular Taylor remainders
thus retain the same bounds on this differentiated family. The genuine
odd null direction used in the stiffness assembly is unchanged by the
tilt: V_B is independent of both rod widths, and their opposite constant
logarithmic rescaling still changes no base area. The nonzero fixed-mode
transfer determinant persists; the finite Dirichlet field and chord
velocities converge by the first-order transfer recurrence on the
positive-time interval. Equivalently, in the envelope computation the
Dirichlet field need not be differentiated: variations of it vanish
from the on-shell energy derivative. Inserting the smooth convergent
background variation and these chord velocities into the true quadratic
action gives its limiting derivative by Riemann summation. For the
non-principal, mixed triangle term even individual smooth-wave
contributions sum to O(d) without needing to differentiate an
unspecified little-o error (extra difference of two fiber values in
each such term); the locally bounded coefficient derivatives preserve
that estimate.

At nu=0 the continuum quadratic action after averaging cos^2 over the
unit torus is
 Q=(1/2) integral_{S0}^{S1}
 [X0 a S0 S u_S^2 - k^2 S^3/(X0 a S0) u^2] dS.
Its on-shell derivative at fixed Dirichlet data is also elementary:
 Q'_a=(1/2) integral [X0 S0 S u_S^2 + k^2 S^3/(X0 a^2 S0) u^2] dS.
Since Bstar U tends to -2 X0 S0, eta=S^2/(2 X0 a S0) gives
 lim U2/U = Q'_a/(2 X0 S0)
          = (1/2) integral eta (u_eta^2+k^2 u^2) d eta >0.
This is precisely the mean of the polarized vacuum constraints in
[Green & Wald, section III](https://arxiv.org/abs/1304.2318) for
P=2 epsilon u cos(kx). For our box it lies strictly between
3.23147156459917 and 3.23147156459920 by independent directed series.
We have not differentiated a mere observed sequence of finite-amplitude
errors or interchanged epsilon and n without controlling this coefficient.

Independent numerical diagnostic (use a clock rather than velocity
coordinate on the same fixed-U tilted family): on the three certified
backgrounds with n/M=5/3,7/4,9/5, the adjoint relative outputs
2.58725986585,2.86588283812,2.99954414465 reproduce the fully assembled
unrestricted second-order solves to within 2e-9; B_clock=3.11039,
3.09128,3.08338 and the auxiliary load derivatives approach zero
(.00189536,.00095274,.00057260). These derivative evaluations are
floating corroboration, distinct from the preceding analytic proof
and the previous rigorous finite-amplitude interval enclosures.
Files: continuum-regge-gowdy-mean-adjoint.py; stock Lean 4.37.1
ReggeGowdyMeanAdjoint source 0833ec44e4ea8b1e233d754bc627ad24f004d385309d018989c802d80a2955f1
checks the algebraic elimination and numerator, but not the real-angle
calculus, analytic implicit functions or differential-equation estimates.
