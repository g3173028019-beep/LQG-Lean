[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two genuinely nonuniform, nonlinear four-dimensional Regge vacua converge around a refined circle
Previously the measurable nonconstant circumference source was understood on an
entire refinement tower only by taking its first two derivatives at zero
amplitude. Here the order of limits can be reversed: there is a single open
source interval, independent of all sufficiently fine resolutions, on which two
full solutions exist and converge at fixed amplitude. We do not impose a
symmetric interior, replace a four-simplex by a scalar stencil, or infer a
nonlinear theorem from agreement at a few grid sizes.

## The actual edges and the singular thin-cell issue
Take precisely the timed triangular bipyramid, three tetrahedra at its timelike
internal edge AB, staircase product with n spacelike circle segments of size
d=1/n. Its boundary is fixed as in continuum-regge-killing-inhomogeneous-tower.md:
the apex/equator vertical edge lengths are d and d(1-p_j), the original
horizontal boundary squares are -3+d²p0²/4 and 3, the boundary diagonal square
across ij is its horizontal square plus d²L_iL_j, L_A=L_B=1, L_C=1-p_j.
Here p0=1/50 and p_j=p0+u f((j+1/2)d) for a fixed smooth real period-one f.
There are precisely 2n distinct free original internal squared lengths:
a_j=-l_j² at a sheet and b_j on its AB diagonal across that segment; all l_j
are positive proper past-to-future clocks. No vertices are interior. The
4D action is the sum of intrinsic cut-segment actions L_d(a,b,a';p_j),
each containing 12 actual four-simplices and its proper cut turns. Their
gluing cancels exactly the artificial cuts, including their first variations.

On a single segment set a=-l², a'=-(l+d v)², b=-l²+d²+d w and define
 B_d(l,v,w,p)=d⁻¹ L_d(-l²,-l²+d²+d w,-(l+d v)²;p).
The small nonuniformities are v,w, NOT the two unrestricted raw square
differences divided by d². Here is why B_d has a joint analytic extension
through d=0 in a tube of radius independent of d around either (l_*,0,0,p0).
This matters: applying an IFT directly to the growing raw length Hessian does
not give this result.

1. Every individual four-simplex has one repeated base vertex r spanning
a true vertical vector of squared norm d²L_r². Use this vector divided by d
and three independent long edges of its nondegenerate projected base tetrahedron
as a Gram basis. Scalar products involving one divided vertical edge are
differences of longer squared distances divided by 2d, plus a regular short
square contribution. They are analytic: when d=0 the lower and upper distances
to any other base vertex agree, and the only varying long squared lengths
in this tube are perturbed by O(d). The vertical norm itself divides exactly.
On the undeformed prisms this rescaled Gram is nonsingular, has one timelike
direction, and all relevant face determinants are nonzero after their
corresponding volume powers of d have been removed. In particular any triangle
whose area depends on either a' or b is timelike (contains the timelike AB edge
or its slanted counterpart); all adjacent tetrahedra at it are timelike.
A tetrahedron with no vertical pair projects to a full nondegenerate base tetrahedron;
one with a vertical pair and this triangle spans a timelike base face
and the spacelike vertical direction. The same assertions hold on a slightly
smaller common tube by continuity, with analytic square roots on a complex
neighbourhood. Four-volume is d times a nonzero analytic function (physical
d>0); an actual vertical-containing face contributes its corresponding single
factor d to its volume, not one factor for each of its long edges.

2. For the two needed first derivatives of the genuine action use the exact
signed Schlaefli variation: sum the appropriate signed interior deficits or
boundary exterior turns times the area derivatives. For the timelike triangles
projecting to three distinct vertices the signed Heron radicand is nonzero and
its long-edge derivatives regular. A vertical triangle instead has Heron
radicand d² times a nonzero analytic factor. In a derivative with respect to
one of its long squares, its numerator is proportional to the DIFFERENCE of
the two long squares plus the short square; this is O(d). Therefore each
proper area derivative extends finitely and analytically even for w,v≠0.
The actual dihedral angles about these triangles also extend. For a
barycentric normal opposite vertex i use its length as tetrahedral
three-volume divided by four-volume with the usual fixed dimension factor.
The two normals opposite the duplicated vertex pair have magnitude d⁻¹
times a nonzero analytic function; the other three have finite nonzero scaled
lengths. The cosine of a dihedral comes as the normalized normal scalar
product, regular after the same scaling, and the sine as a fixed positive
multiple of triangle area divided by four-volume and the two normal lengths.
If both normals are large the triangle projects to three distinct vertices:
sine is O(d) analytic, cosine tends to +1 or -1. The true interior angle then
extends via asin(sin) or pi-asin(sin), not a singular derivative of acos at
its endpoint. With one large normal the triangle is nonvertical and sine has
a finite nonzero limit; with neither it is vertical and its d cancels that
of the four-volume, again with finite nonzero sine. Choose the actual local
branches for real d>0 and continue. In particular the possible thin-wedge
turns do not introduce |v|, log d, or blowups. The constant multiples of
face area at the boundary are harmless by the same area argument.

3. It follows before putting anything on shell that
 B_{d,v}=-2(l+d v)L_{d,a'},  B_{d,w}=L_{d,b}
are jointly regular at zero. On the remaining baseline v=w=0, the raw
diagonal solves its row at every l,p and the segments are congruent.
B_d there equals the known complete uniform circle action I_n(l,p),
with effective centre apex-ring square -3+d²(p0²-p²)/4. Explicitly this is
the sum of weighted base length-deficit terms and
 (2/d) sum A_f r_f atan(d p_Kf/(2 r_f))
over the finite base tetrahedra and their faces (notation as in
continuum-regge-killing-circle-dynamics.md). It is analytic in d² including
zero; p-dependent boundary-only terms may equivalently be normalized
identically on both branches. Integrating the two regular gradients along
the short straight path from (0,0) proves that B_d itself extends analytically.
This construction computes B_0, and all of its needed derivatives, from a
fixed list of original Gram/Heron expressions, not from a fitted continuum
ODE. Restricting to smaller tubes gives O(d) convergence with fixed numbers
of derivatives by the analytic Taylor bound.

## Eliminate only the true slanted equations
At v=w=0, B_w=0 for all l,p. Write P=L_ab, Q=L_ba', G=L_bb for the raw
four-dimensional mixed derivatives. The independent thin-cell contractions
in continuum-regge-killing-inhomogeneous-tower.md give
 dP,dQ -> -m, dG -> 2m, m=(delta+A)/(8l),
 delta=2pi-6 atan(T), T=sqrt(3/(l²-15)),
 A=6[1/2+l²/(8(l²/4-3))]T.
These off-shell identities give m>0 at both actual solutions F=delta+p A=0.
Since B_ww=dG, the analytic IFT gives a unique w=W_d(l,v,p) near 0 on a
COMMON tube. W_d(l,0,p)=0. The reduced action
 S_d(l,v,p)=B_d(l,v,W_d,p)
is analytic through zero; its values at d>0 are the original length action
with the actual diagonal field equation solved.

At v=0 the proper end-clock forces in the cut segment agree exactly; each
equals d F_n(l,p)/2, as shown previously by the individual horizontal and
vertical hinge areas. Thus S_{0,l}(l,0,p)=F and S_{0,v}(l,0,p)=0. To obtain
the kinetic term without guessing a normalization, write U(l,l') for the
reduced (not divided by d) segment generating function. No 4-simplex contains
both adjacent AB horizontal edges, hence U_12=-4l²PQ/G on this baseline by
the exact slanted Schur complement. Symmetry of the two forces along l=l'
implies U_11=U_22 there and U_22+U_12=d F_{n,l}/2.
Putting t_n=2PQ/G therefore gives
 S_{0,vv}(l,0,p)=lim d U_22=2 l² m>0
near either root. This controls the genuine Legendre twist throughout a
smaller neighbourhood, including nonzero v. Nothing here estimates
arbitrary large jumps between adjacent independently assigned clocks.

## Exact nonlinear discrete equations and the fixed-amplitude limit
The original contribution after eliminating b_j is exactly
 d S_d(l_j,v_j,p_j), v_j=(l_{j+1}-l_j)/d.
Use conjugate spatial momenta with the proper-clock coordinate. Differentiating
this actual action at fixed opposite endpoint gives
 pi_j=S_{d,v}(l_j,v_j,p_j)-d S_{d,l}(l_j,v_j,p_j),
 pi_{j+1}=S_{d,v}(l_j,v_j,p_j).
Their matching is equivalent to ALL horizontal Regge equations and the
previous elimination supplies ALL slanted equations. By the positive twist,
the first equality determines v_j from l_j,pi_j,p_j. The step is exactly
 l_{j+1}=l_j+d v_j,    pi_{j+1}=pi_j+d S_{d,l}.
No normalization choice of time evolution is present: y is a spacelike
circle and this is a variational shooting map around it.

Define the limiting Hamiltonian vector field V by v determined uniquely by
pi=S_{0,v}(l,v,p); then V(l,pi,p)=(v,S_{0,l}(l,v,p)).
For each of our two chambers, the genuine update is
 X_{j+1}=X_j+d V(X_j,p((j+1/2)d))+O(d²)
uniformly jointly in a smaller phase tube and in the boundary parameter u,
including the first derivatives in X,u. This is first-order consistency by
the already-established analytic extension and the uniform twist, not an
assumption about an effective field equation. On a further smaller initial
tube for one period around either unforced equilibrium the exact ODE exists,
and its time-d flow has the same expansion. Discrete Gronwall yields O(d)
convergence of positions, momenta, and the derivative of the whole
one-circle return with respect to initial data and u (or append the usual
variational equations). The bounds extend to small complex initial data and
u, since f can be taken real smooth in y and we complexify only u and phase.
Thus all fixed parameter derivatives can also be controlled on smaller tubes.

At u=0 the limiting short and long clock equilibrium values are respectively
3.8832339046... and 3.9389970670.... Their actual full Jacobi monodromies
have multipliers exp(±i 0.7824612...) and exp(±0.4912838...), respectively,
from the independently computed true raw coefficients. Equivalently
2l²m q''=F_l q, with F_l<0 at the short root, F_l>0 at the long root,
and neither period-one solution resonant. Thus D_X(Phi_0-id) is invertible
in both neighbourhoods. Precondition the nearby return equation by this
fixed inverse; on a small ball its iteration is a uniform contraction for
all sufficiently small |u| and sufficiently fine d, by the proved C¹
convergence. It maps the ball into itself by the residual bound. This gives
a COMMON u0>0 and, on |u|<u0, one genuine n-step periodic orbit in each
neighbourhood converging O(d) to its limiting nonlinear orbit. Intersect
the two source intervals. Reconstruction gives the same O(d) estimate for
the discrete velocities and the scaled diagonal w as sampled at segment
starts (using the smooth p field). These are local uniqueness statements;
other distant Regge solutions are not excluded.

In particular for f=cos(2pi y), fix ANY sufficiently small nonzero real
amplitude independently of d. The limits are two nonconstant proper clock
profiles, even though the measured equatorial circumference is the same in
total. The k=1 first harmonics start at -.02704385481 u and -.02608804004 u.
Their *mean* clock shifts are respectively +.61211644873 u²+O(u⁴) and
-.26867558119 u²+O(u⁴) by the earlier computed mean coefficients and analytic
convergence. Translation by a half-period changes u to -u without changing
the mean, giving the even expansion in the limit (already exact at even n).
Consequently the opposite signs hold for actual fixed-amplitude profiles,
and then for their sufficiently fine discrete counterparts relative to the
respective u=0 clocks. The two vacua remain separated by an order-one
difference in the underlying proper time. This is stronger than convergence
of derivatives at zero, and distinct from the earlier certified n=4 finite
experiment with a different boundary source. No explicit numerical lower
bound on u0 is asserted.

Status: analytical regularization/IFT/ODE argument using the independently
certified original thin-cell derivatives, frequencies and signs in the cited
project notes and certificate scripts; not a claim that this entire nonlinear
analysis is checked by the Lean kernel. Only the spacelike fibre is refined;
the Lorentzian base remains a fixed finite triangulation, not a
four-dimensionally shape-regular continuum or a physical EPRL ensemble.
