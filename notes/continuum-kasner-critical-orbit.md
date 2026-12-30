[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Complete critical LRS orbit and its displaced causal endpoint

Continuation of continuum-kasner-singular-layer.md, same fully
constrained and adaptively clocked Gentle prisms, not a new
regularization. At finite n the statements are convergence on compact
subintervals of the critical rescaled orbit, not passage of any finite
Regge simplex THROUGH its own null strut.

Set alpha=sigma/4>0, g=(1-alpha P²)^(-1), P=X'<0 for the fast axis,
and S=Y=Z. Initially X=S=1 and P=P0=-2/(3+sqrt(9+sigma)) at
rescaled central time u=1. All the true critical equations from the
previous note simplify using their (primary) lapse constraint:
  S'=-2 S P g / X,
  P'=4 P² g/[X(4g-3)],
  S''=2 S P² g(2g-3)/[X²(4g-3)].
For example the remaining transverse Euler equation is
P S'+X S''+SgP'=0. Differentiate the lapse-derived S' and insert it in
this equation; the multiplier of P' is g+2P G''=g(4g-3)>0. The fast
Euler equation follows independently from the vacuum energy derivative:
dH/du=sum V_i(L_Q-dL_V/du)=0 and P!=0, the other two vanish. Thus
this is an integration of the three spatial and one lapse equation,
not a Friedmann equation replacing them.

As P is strictly increasing in u, use it as coordinate. Then
 d log X/d log |P|=(1+3alpha P²)/4,
 d log S/d log |P|=-(1+3alpha P²)/[2(1-alpha P²)].
Integration fixes the ACTUAL orbit:
 X(P)=|P/P0|^(1/4) exp[(3alpha/8)(P²-P0²)],
 S(P)=|P/P0|^(-1/2) (1-alpha P²)/(1-alpha P0²),
 du/dP=X(P)[1/(4P²)+3alpha/4].
The temporal Hessian controlling the exact forward or backward matched
positive strut is positive ALL along this regular critical orbit:
 (X'',S'',S'')^T L_vv (X'',S'',S'')
 =8 S² P⁴ g² [4g(g-1)+3]/[X³(4g-3)] > 0.
The spatial Hessian remains regular as in the preceding note. On
any compact subinterval of P in (-1/sqrt(alpha),0) the estimates for
the original finite-n angle/endpoint maps are uniform. The same IFT,
midpoint convergence and positive complementary lapse selection
therefore construct genuine four-equation finite Regge solutions
approximating this whole portion, also backwards from the initial
slab. The strut distances remain strictly timelike on such a compact
subinterval.

**Past endpoint vs the nominal GR singularity.** The past causal
boundary P*=-1/sqrt(alpha) is reached in finite rescaled proper
time u*, because du/dP has a strictly finite, positive limit.
X* is finite and positive, unlike the divergent negative-exponent
classical Kasner scale factor. S' tends to a finite positive limit
and S~S'_*(u-u*) while X->X*. The limiting spatial three-volume
therefore vanishes quadratically in proper time, not linearly.
At the other end P→0 the proper-time integral diverges; there is
no analogous finite future endpoint.

With the explicit mu=1/4 benchmark, P0=-1/4, P*=-1/2, alpha=4.
Along the past interval X(P)>=1 (strict except at P0), hence
  1-u* > integral_(-1/2)^(-1/4) [1/(4P²)+3]dP = 5/4.
In particular u* < -1/4. THE GENUINE UNDERRESOLVED PRISM SOLUTIONS
can traverse the calibration's nominal GR time u=0 with still-positive
scales and strictly timelike struts: [-1/4,1] is a compact regular
subinterval of their critical limiting orbit. For orientation only,
X*=2^(1/4)exp(9/32)~=1.57544 and u*~=-0.54174909 by scalar quadrature.
The actual calibrated data differ in rescaled fast velocity from GR,
as the exact finite constraint requires; this is NOT a physical bounce
or a resolution of a singularity by LQG.

The actual measured six sections on this orbit in units T^-2 are
(g P'/X,S''/S,S''/S) and
(P S'/(XS),P S'/(XS),(S'/S)²). As u→u*_+ the last one behaves
as (u-u*)^-2 with coefficient one. The other five are O((u-u*)^-1),
since g diverges like 1/(u-u*) and P' and S'' remain finite.
Thus the normalized dual-cell quadratic curvature satisfies
  (u-u*)⁴ T⁴ K_hinge,crit -> 4
instead of the resolved LRS Kasner 64/27. This last comparison uses
the articulated iterated limit: take the exact finite Regge solutions
to the regular critical orbit on compact subintervals first, then
approach u*. A diagonal family also exists by compact exhaustion,
but no uniform error all the way to a null strut at fixed n is proved.

Core ReggeKasnerCriticalOrbit 809e1422 checks differential identities,
Euler and adaptive numerators and the independent rational clock gap.
The integrated formulas, switching the coordinate to P, convergence
of constrained finite solutions and endpoint singular asymptotics
are analytic.
