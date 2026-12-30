[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Resolving an approaching curvature singularity with actual Lorentzian Regge solutions

The four original rectangular-prism Regge equations of [Gentle,
arXiv:1208.1502v1](https://arxiv.org/abs/1208.1502) are used unchanged.
The cell count per torus axis is n. Previous fixed-time convergence
excluded the singularity. Here the center time T itself tends to zero,
the positive matched central lapse satisfies h/T->0, and all three
spatial matches plus the original strut equation still hold. We
construct solutions in a finite ratio-of-times neighborhood of T; this
is not a statement that every choice of data at t=1 evolves into this
particular critical branch, nor a continuation through t=0.

For Kasner exponents p_i with sum p_i=sum p_i^2=1, let p_min be their
unique negative exponent in a nonflat case. If n T^(1-p_min)->infinity,
constraint-matched finite prisms CAN resolve this approaching
singularity: on each fixed T<=t<=C T, their rescaled scale factors,
velocities and all six directly measured prism sectional curvatures
converge to Kasner. In particular
  T⁴ K_hinge(T u) -> -16 p1 p2 p3 / u⁴,       1<=u<=C.
Here K_hinge is the quadratic scalar made from the six *dual-area
normalized actual rotations and rapidities*, not the pointwise scalar
inside a flat simplex. For LRS (-1/3,2/3,2/3) the required resolving
parameter is n T^(4/3), not merely n nor the number of time slices.

At the critical scaling n T^(4/3)->1/4, there are instead explicit
genuinely constrained data and physical Regge solutions for which
   T² Rhat_00 -> -1/7,
where GR Kasner gives zero. Both the nominal GR datum and the actual
constrained datum have strictly timelike struts at this scale. This
is an underresolved *joint limit*, not a violation of the standard
Regge convergence to Einstein at fixed nonzero proper time.

## Rescale the finite action before expanding

Put t=T u, q_i=T^(p_i) X_i, v_i=T^(p_i-1) P_i and
 sigma_i=n^(-2) T^(2p_i-2).
With r=sqrt(1-b²-c²) define
 Phi(b,c)=[r atan(bc/r)-b atanh(c)-c atanh(b)]/(bc).
The removable axis values are obtained by analyticity; Phi is even in
each argument on the regular causal chart. The exact finite slab action
of continuum-kasner-action.md becomes
  (h/T) sum_cyc Xbar_i P_j P_k Phi(sqrt(sigma_j)P_j/2,
                                    sqrt(sigma_k)P_k/2).
This is an identity, as sum p_i=1. In particular no 1/T times a
Taylor remainder has been silently differentiated. At small max sigma,
Phi=-1+O(max sigma) uniformly with all the needed derivatives on the
fixed rescaled phase tube. The original constrained midpoint, analytic
velocity Hessian, positive-lapse energy matching and discrete Grönwall
proofs from continuum-kasner-discrete.md now apply uniformly to these
THREE independent small parameters. The singular-time phase error in
rescaled variables is O(max sigma+(h_0/T)^2); choose exact initial
constraint data by the same regular transverse IFT. The spatial
rotation ratio contains atan(z)/z with z=b_j b_k/r, and the boost
hinge contains the derivative of atanh b_i; in these rescaled
variables the former is 1+O((max sigma)^2) and the latter 1+O(max
sigma). Keeping the original barycentric dual area therefore gives
the same dimensionless error O(max sigma+(h_0/T)^2) in T² times
each sectional curvature. This proves the resolved assertion.

## The critical layer is an actual, different equation

Specialize to p_x=-1/3, p_y=p_z=2/3 and n T^(4/3)->mu>0.
Write sigma=1/mu². Now sigma_x->sigma while the other two parameters
vanish (sigma_y=sigma_z=sigma_x T²). The fast boost must NOT be
expanded. Directly at c->0, r atan(bc/r)=bc+O(c³) and b atanh(c)=bc+
O(c³), so Phi(b,0)=-atanh(b)/b. In a strictly timelike neighborhood
this convergence holds in every finite derivative. Writing
P=X', Q=Y', R=Z' and
 G(P)=2 atanh(sqrt(sigma)P/2)/sqrt(sigma), g=G'(P),
the resulting exact limiting normalized Lagrangian is
  L=-X Q R - (Y R+Z Q) G(P),
  H=L-v L_v = X Q R + (Y R+Z Q) P g.
This anisotropic effective action was obtained from all four original
finite equations before variation. At X=Y=Z=1, Q=R=u=2/3, strong
convergence to P=-1/3 would violate H=0 for every sigma>0 where
that slope is timelike: H=-sigma/[81(1-sigma/36)]. Thus there is
a genuine obstruction to simultaneously matching GR lengths and
tangents at fixed finite mu even though n->infinity.

The actual constrained fast velocity is the unique negative solution
 P=-2/[3+sqrt(9+sigma)],     Pg=-1/3,
 g>=1,  sigma=36g(g-1).
For any fixed mu>0 this P is strictly inside the causal chart
1-sigma P²/4>0 and dH/dP is positive. Regularity of the velocity
Hessian follows e.g. from
 det L_vv = X² (Y R+Z Q) G''(P)-2XYZ g² < 0
at this positive-volume initial point. The exact nearby finite-n
slab constraint is therefore solvable for P at the initial midpoint,
with Q=R, all rescaled lengths fixed there and no tolerance imposed.

Under Y=Z=S the TWO independent spatial Euler equations at that
point, with A=X'', B=S'', are
 -u²+2(u²+B)g+2u G''A=0,        P u+B+g A=0.
The third spatial equation coincides with the second by the actual
y,z symmetry (the unreduced velocity Hessian is invertible).
Since G''=-6g²(g-1) here, their solution is
 A=4/[9g(4g-3)],           B=(4g-6)/[9g(4g-3)].
The actual endpoint-lapse curvature, four times U_hh in the notation
of continuum-kasner-discrete.md, evaluates to
 (A,B,B)^T L_vv (A,B,B)
 =8[4g(g-1)+3]/[81g²(4g-3)] >0.
This is the decisive extra condition for fully discrete constrained
solutions: not merely an ODE residual. It stays positive on a small
fixed rescaled-time tube. The previous analytic positive forward
lapse construction works on that tube uniformly for all nearby
finite sigma_i: solve the first exact midpoint constraint, solve the
regular Legendre equations, and match U(h_next)=U(-h_old) on its
positive branch. Consequently h_next/h_old=1+O(h_old/T) and the
genuine finite solution converges in rescaled phase to the above
critical ODE on a fixed interval [1,1+c_mu]. Use the first interior
node just after the calibrated midpoint for the following measurement;
its rescaled time tends to one.

## Measured finite-prism curvature, not just an effective acceleration

Use the actual boost defect
  2[atanh(b_+)−atanh(b_-)]
and its projected barycentric dual in continuum-kasner-holonomy.md.
At a common interior node the left/right endpoint Legendre solutions
give (P_+−P_-)/((h_++h_-)/(2T))->X''. The directed dual has leading
area equal to the local axis length times this average physical step,
divided by n. Taylor of atanh at a FINITE fast b contributes g, while
the slow two factors tend to one. Thus T² times the three timelike
sections tends to (g A,B,B) at X=S=1. The three spatial sections
tend to (P u,P u,u²), because every transverse pair contains at
least one vanishing half-slope, so atan(z)/z->1. In (-+++) signature,
Rhat_00 is minus the sum of the three timelike sectional readouts.
Accordingly
  T² Rhat_00 -> -4(g-1)/[3g(4g-3)].
For mu=1/4 specifically, take T_n=(4n)^(-3/4). The true fast slope
is P=-1/4, b=-1/2, g=4/3. The accelerations are exactly A=1/7,
B=-1/42, the actual measured sections are (4/21,-1/42,-1/42) and
(-1/6,-1/6,4/9), hence the Ricci readout -1/7. The nominal Kasner
datum has b=-2/3, also perfectly timelike, but its actual limiting
strut residual is -16/45. At g->1 all six readouts return to Kasner
and Rhat_00 vanishes. At constant critical resolution the largest
physical cell edge/curvature-radius ratio is of order one; this is
not a claimed new matter source or an anomaly of Einstein gravity.

Independent exact-kernel checks: ReggeKasnerSingularLayer 9c66c0ba
validates the rescaled Euler balance, positive-lapse numerator, hinge
trace and rational causal examples. As a non-proof regression, direct
35-digit differentiation of the *unexpanded* three-function finite
prism Lagrangian and an actual numerical root of its strut H=0 at
n=200 and n=20000 yield T²Rhat_00=-0.1428897163 and -0.1428571754,
respectively. The real nonuniform limit, IFT and adaptive finite-step
assembly above are analytic, not an end-to-end Lean receipt.
