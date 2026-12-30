[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Effective standard LQC with a massless scalar clock and positive radiation: finite scalar-clock horizon

CP13 analytic calculation in the standard improved-LQC effective Hamiltonian with two separately conserved positive fluids. The preceding actual adaptive metric scattering showed a nonzero late comoving radiation state-difference coefficient. A natural conditional test is to include a positive separately conserved radiation fluid at the homogeneous effective level and ask whether the massless scalar can still serve as a global clock. This is not a derivation of radiation production backreaction from the original test-field quantum dynamics; the effective-fluid truncation is stated explicitly. It uses the ordinary improved-LQC sine Hamiltonian (the general effective Friedmann form is standard; the actual radiation Maxwell sector and its effective limit are also studied in PhysRevD.90.123538, 2014).

## Actual effective constraint and bounce

Take volume V=a³ (a fiducial coordinate volume absorbed), {b,V}=4pi G gamma, positive constants p_phi and radiation comoving density R_c. The standard mu-bar effective constraint with massless scalar and radiation is
```
C_eff= -rho_c V sin²(lambda b) + p_phi²/(2V) + R_c V^-1/3 =0,
rho_c=3/(8pi G gamma² lambda²).
```
This is the standard polymerized gravity term with the two conserved matter contributions, not an ad hoc modification of the resulting Friedmann equation. Hamilton's equations give
```
rho_s=p_phi²/(2a⁶)=S/a⁶, rho_r=R_c/a⁴,
rho=rho_s+rho_r, P=rho_s+rho_r/3,
H²=(8pi G/3) rho(1-rho/rho_c),
dot H=-4pi G(rho+P)(1-2rho/rho_c),
dot phi=p_phi/a³.
```
For the fixed R_c>0, rho decreases strictly with a>0, diverges at zero and tends to zero at infinity. There is a unique bounce a_b>0 at rho=rho_c, with dot H>0 there because rho+P>0. The contracting and expanding effective solutions extend to a→infty at both proper-time ends. At late a, rho_r dominates and H asymptotes to positive constant times a^-2 on the expanding branch. Thus proper time to infinity diverges, the scale grows like sqrt(t), the effective curvature decays and the metric is asymptotically classical radiation dominated. The bounce has finite nonzero minimum and smooth finite curvature. The same geodesic completeness argument as in the earlier FLRW packet (positive global minimum and proper time covering R) applies.

The key distinction is the original scalar clock: dot phi>0 but it becomes integrable at large proper time in a radiation-dominated regime.

## Exact dimensionless clock law

Let
```
a_*=(S/rho_c)^(1/6), y=a/a_*,
eps=R_c/(rho_c a_*⁴)>0,
s=sqrt(12pi G) (phi-phi_b).
```
Then
```
rho/rho_c=y^-6+eps*y^-4,
y_b^6=1+eps*y_b²,
H=H_* y^-3 sqrt(1+eps*y²) sqrt(1-y^-6-eps*y^-4),
H_*=sqrt(8pi G rho_c/3).
```
Since p_phi/a_*³=sqrt(2rho_c), and dot y=y H, on the expanding branch the exact scalar-clock derivative is
```
ds/dy = 3/[y sqrt(1+eps*y²) sqrt(1-y^-6-eps*y^-4)].
```
For eps=0, this reproduces the usual pure massless-scalar effective law s=arcosh(y³), with unbounded clock range. At every eps>0 the integrand is locally integrable at the bounce y_b (the density ratio has a strictly negative derivative there, so the square root vanishes with order one half), and at infinity it is asymptotic to 3/(sqrt(eps) y²). Therefore
```
s_infty(eps)=3 int_{y_b}^infty dy/[y sqrt(1+eps*y²) sqrt(1-y^-6-eps*y^-4)] <infty.
```
The contracting branch reflected about the bounce has the opposite finite endpoint; s is a good strictly monotone local clock but covers only (-s_infty,s_infty) for the full proper-time history. The unbounded-clock sLQC description cannot simply be assumed unchanged when positive radiation becomes dynamically significant.

## Small positive radiation asymptotic, including the finite constant

The spectator produced energy may be very small initially; the lifetime of the scalar-clock approximation is then logarithmically long, not infinitely long. We compute the exact small-eps asymptotic of this homogeneous effective model.

Split the clock integral into
```
s_infty/3 = I_0(eps)+I_1(eps),
I_0=int_{y_b}^infty dy/[y sqrt(1+eps*y²)]
    = asinh(1/(sqrt(eps) y_b)),
I_1=int_{y_b}^infty dy/[y sqrt(1+eps*y²)]
          [1/sqrt(1-y^-6-eps*y^-4)-1].
```
The exact integral for I_0 follows by differentiating asinh(1/(sqrt(eps)y)). As eps→0, the strictly monotone bounce equation gives y_b→1. Thus I_0=(1/2)log(1/eps)+log 2+o(1).

In I_1 put x=y/y_b. The density ratio becomes A_eps x^-6+B_eps x^-4 with A_eps=y_b^-6, B_eps=eps*y_b^-4, A_eps+B_eps=1 and A_eps→1, B_eps→0. Near x=1 it is at most x^-4 for x>=1, so the square-root singularity in the integrand is dominated by C(x-1)^-1/2 independent of small eps. At x>=2 the bracket is bounded by C x^-4 (use the elementary mean-value bound of (1-q)^-1/2-1 for q≤1/16). The exterior factor is at most 1/x. Thus dominated convergence applies and gives
```
lim I_1 = int_1^infty dy/y [(1-y^-6)^-1/2-1]
        = (1/3) int_0^1 dz/z[(1-z²)^-1/2-1]
        = (1/3) log 2.
```
For the last equality set z=sin theta; the difference integral becomes int_0^(pi/2) tan(theta/2)dtheta=log 2. Consequently
```
s_infty(eps) = (3/2) log(1/eps) + 4 log 2 + o(1), eps↓0.
```
This includes the finite bounce/transition contribution, not just estimating the equality epoch.

## Endpoint scaling and actual physical meaning

At fixed eps>0, as y→infty the remaining scalar clock and proper time satisfy
```
s_infty-s ~ 3/(sqrt(eps) y),
t ~ y²/(2 H_* sqrt(eps)).
```
The first follows by integrating ds/dy asymptotic; the second follows from dt/dy=1/(y H)~ y/(H_* sqrt(eps)). Consequently
```
V=a_*³ y³ ~ 27 a_*³ /[eps^(3/2) (s_infty-s)^3],
t ~ 9/[2 H_* eps^(3/2)(s_infty-s)²] -> infty .
```
V diverges at a finite internal scalar clock, but proper time diverges there. This is not a finite-time metric singularity: it is the endpoint of this material clock's coverage. The late effective proper-time flow is radiation-like H~1/(2t), dot H~-1/(2t²), Kretschmann~(3/2)t^-4. The scalar clock has effectively ceased to parameterize arbitrary further cosmological proper time, despite never reversing direction.

If the preceding radiation state-difference coefficient of the adaptive test field were approximated by a separately conserved positive radiation component after production, this model shows the clock issue that then needs to be faced. It does not assume the full joint quantum state maintains an exact classical radiation fluid throughout the bounce, does not calculate the actual renormalized total stress or interaction, and does not prove the scalar plus radiation quantum constraint/deparametrization. It is a precise conditional effective prediction of standard polymer dynamics with positive radiation, complementary to the earlier test-field late-time inconsistency.
