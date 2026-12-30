[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Generic homogeneous Kasner singular layer: a conserved shear changes the pole

This removes the equality of the two transverse Kasner exponents in
continuum-kasner-critical-orbit.md. On the original finite Lorentzian
prism, calibrate at t=T against ANY nonflat Kasner triple with one
fast negative exponent p_x and two unequal, positive p_y,p_z.
n T^(1-p_x)->mu in (0,infinity); h/T->0. Rescale as before.
Only the fast-axis sigma survives; both slow-axis sigmas vanish.
All statements on compact portions of the derived limiting orbit are
approximated by solutions of all four original finite Regge equations.
Endpoint singular powers take this compact-subinterval limit FIRST.

Use the same exact critical L=-X QR-(YR+ZQ)G(P), with X'=P<0, Y'=Q,
Z'=R, alpha=1/(4mu²), z=1-alpha P², g=1/z. Initially X=Y=Z=1
and prescribe Q=p_y,R=p_z. The true strut sets P/z=p_x, hence the
unique timelike fast choice is P0=2p_x/(1+sqrt(1+4alpha p_x²)).
In the regular region introduce two constants
 D=X g (Y R+Z Q)>0,         J=X (ZQ-YR),      j=J/D .
These are conserved, not fitted parameters. Indeed,
 -d[(YR+ZQ)g]/du=-QR by the fast Euler equation; differentiating D
then gives the strut H times X-independent factors (precisely
D'=P g (YR+ZQ)+X QR=H=0).
For J' cancel the two QR terms and insert
 X Y''+P Y'+Y g P'=0, X Z''+P Z'+Z g P'=0 from the other Euler
equations. At the initial point j=z0(p_y-p_z)/(p_y+p_z), so
0<|j|<z0<=1. D and J follow from the unreduced action; they would
be missed by imposing local rotational symmetry at the start.

Write V=YZ, delta=4z-3z²-j². The lapse and both constants imply
 V=D(j²-z²)/(4P),   V'=Dz/X,   d log(Y/Z)/du=J/(XV).
Since V_P=D delta/(4P²), the fast dynamics is
  P'=4P² z/(X delta)>0       for |j|<z<=1 .
In fact delta>4z(1-z)>=0 here. Direct integration, with
d tau/dP denoting rescaled proper time, gives the whole orbit:
  X/X0=|P/P0|^[(1-j²)/4] exp[3alpha(P²-P0²)/8] (z/z0)^(j²/8),
  (Y/Z)/(Y0/Z0)=[(z-j)/(z+j)]/[(z0-j)/(z0+j)]
                   * |P/P0|^(-j) * (z/z0)^(j/2),
  d tau/dP=X delta/(4P² z).
For example d log X/d log|P|=[1+3alpha P²-j²/z]/4; this verifies
the logarithmic factor in X. Recover positive Y,Z from the product
and ratio. The four original limiting equations follow: the first
integrals and the lapse give both transverse Euler equations (their
difference from J and sum via V, or direct insertion below), and the
constraint derivative plus P!=0 fixes the fast Euler equation.

There is no hidden loss of the positive adaptive strut on a regular
compact portion. Put H_y=Y'/Y=-2P/[X(z-j)], H_z=-2P/[X(z+j)].
Then
 Y''/Y=(P²/X²)[2/(z-j)-4/delta],
 Z''/Z=(P²/X²)[2/(z+j)-4/delta].
The full Hessian is invertible since its determinant
X² V' G''-2XYZg² is negative. Contract the actual acceleration with
that Hessian (not a guessed lapse):
  (P',Y'',Z'')ᵀ L_vv (P',Y'',Z'')
   = (V P⁴/X³) 8(4-delta)/[(z²-j²)delta] >0.
Here delta<=4z-3z²<=4/3. Thus the analytic positive forward/backward
lapse-matching argument and uniform compact-interval comparison carry
over to genuinely sheared finite-n initial data. The raw three-function
finite action has convergent derivatives as long as the causal chart
and positive spatial scales are regular.

## Traceable qualitative difference from the symmetric sector

In the past, one transverse scale factor now collapses at finite
P*=-sqrt[(1-|j|)/alpha], where z*=|j|>0. So the fast strut remains
STRICTLY TIMELIKE (alpha P*²=1-|j|), unlike the j=0 null boundary.
At that point V_P=D alpha |j|>0 and d tau/dP=X* alpha>0 is finite.
If j>0, Y vanishes linearly in s=tau-tau* while Z and X approach
strictly positive limits; j<0 interchanges Y,Z. This can be read
directly from V~const*(z-|j|) and the above ratio. In particular
the three-volume vanishes linearly, whereas the exactly symmetric
critical solution gave the power two. Neither result continues a
Regge solution across zero spatial volume.

For j>0, H_y~1/s, H_z->-P*/(X*|j|) and H_x->P*/X*. The corresponding
actual normalized sections are the same hinge measurements as before:
(gP'/X,Y''/Y,Z''/Z) and (H_x H_y,H_x H_z,H_y H_z). Y''/Y has
1/s coefficient -P*/X* by the true transverse equation, H_x H_y
has +P*/X*, and H_y H_z has -P*/(X*|j|). The other three are finite.
For j<0 just exchange the slow axes. Consequently
  s² T⁴ K_hinge,crit -> 4(P*/X*)²[2+1/j²] >0 .
At fixed nonzero shear this is a SECOND-order, not a fourth-order,
curvature-squared pole in the rescaled time; precisely j=0 instead
gave s⁴ T⁴ K -> 4. The j->0 limit of the sheared endpoint behavior
is nonuniform; the pole formulas cannot be interchanged. This is
a property of a critically UNDERresolved classical Regge family,
not a modification of the adequately resolved GR Kasner singularity.

Exact distinct-axis sample: (-2/7,3/7,6/7), alpha=2. Then P0=-1/4,
z0=7/8, j=-7/24, delta0=161/144. At the first-node limit
(P',Y'',Z'')=(9/46,-75/644,-3/322), T² Rhat00=-9/92. At the late
past endpoint P*²=17/48, still inside the cone. Stock
ReggeKasnerCriticalShear 69536ecd independently checks the first
integral algebra, the unreduced lapse Hessian numerator and the
physical rational example. Integration and singular asymptotics are
analytic as explicitly distinguished in earlier prism notes.
