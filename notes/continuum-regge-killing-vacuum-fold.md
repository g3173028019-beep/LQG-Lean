[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Identical finite physical boundary, two genuine curved vacuum fillings and a computed action split
The earlier +2% equatorial circumference has a unique physical clock
near 4. Do not extrapolate that uniqueness when the boundary is changed.
On exactly the same Lorentzian triangular bipyramid × spacelike circle
with the same fixed boundary base lengths, shrink rather than expand
the equator by 2%. For every n≥3 circle subdivisions, the *same complete
induced boundary* now admits at least two distinct, pristine vacuum
solutions of the original 4D length equations. Their physical proper
times and curvature rotations differ; neither can be removed by a
vertex label or a retuning of coordinate lapse. Their *difference*
of on-shell actions is strictly nonzero and independent of any boundary
counterterm. There is a genuine fold leading to a transition from
two fillings to none within this well-specified geometric sector.
The count is exact in the prismatic sector, not a classification
of all other 4D fillings with these boundary lengths.

## Reduction of the exact angle equation and the all-fibre limit
Let p be the positive fractional circumference contraction, so
ε=−p from continuum-regge-killing-circle-dynamics.md. Set
 x=sqrt((l²−15)/3)>0 (the entire nondegenerate one-axis chamber);
 s=1/n², r²=3(1+x²)/4, R²=r²+p²s/4, t=1/x, B=1/2+l²/(8R²).
The exact original proper-clock Euler row from that note is
 F=6[ atan x−π/6+(p/x) B atanc(p sqrt(s)/(2R x)) ] .
Only x<1/sqrt(3) can solve it for p>0, since beyond this range the
deficit and the coupling term are both positive. At s=0 the entire
nonlinear physical branch has the explicit parametric representation
 p=P(x)=(π/6−atan x) x(1+x²)/(3+x²).
It vanishes at both ends and is positive inside. Writing
Y=x(1+x²)/(3+x²), its derivative has sign
 π/6−atan x − Q(x),   Q=x(3+x²)/(x⁴+8x²+3),
since Y'>0. The first term strictly decreases to zero, while Q
strictly increases on this interval: its derivative numerator is
9−15x²−x⁴−x⁶>0 for 0≤x²≤1/3. Thus there is exactly one critical
point x_*=0.28885769646258…, and P''(x_*)<0. Its actual l_* is
3.90516533663006…, contraction p_*=0.02460238982685… . For
0<p<p_* there are two clocks; for p=p_* they coalesce; for p>p_*
there is none in this chamber. In particular a linear interpolation
from the single flat filling at p=0 would miss the second branch:
it enters from the limiting degenerate tetrahedra x=0, but at the
stated nonzero p its four-dimensional simplices are nondegenerate.

The nonlinear fold persists on all sufficiently fine circles, not
just after the fibre has been sent to infinity. Introduce v=p/x,
so the equation becomes (π/6−atan x)=v B atanc(v sqrt(s)/(2R)),
R²=r²+x²v²s/4. This is uniformly analytic through x=s=0 for bounded
v. At s=0 its derivative in v is B0=(3+x²)/(1+x²)>0. Hence on
0≤x≤1/sqrt(3) a unique smooth analytic v_s(x) continues the limiting
one. No other near-critical roots escape this compact regime: if
p≤.03, n≥3 then B≥2, R≥sqrt(3)/2; the integral or
atan z ≥ z/(1+z) gives
 vB atanc(v sqrt(s)/(2R)) ≥2v/(1+v/(3 sqrt(3))).
A stationary root must therefore have v<.28. The implicit derivative
is uniformly nonzero on that bounded range for small s. The curves
P_s=x v_s converge in C² to P; the strict interior maximum persists
uniquely, with no other extrema since P' stays bounded away from zero
off its neighborhood. They keep both endpoints at zero. The leading
finite-circle shift of the critical contraction is POSITIVE:
 p_*(s)=p_*(0)+s x_* v_0³/(4r²)
          [(B0−1/2)x_*²/B0+1/3]+O(s²),
coefficient about 0.0000220793611 in the adopted units. This follows
by expanding atanc about zero; the shift in x_* contributes nothing
at first order because P'(x_*)=0.

## Identical boundary and distinct functional values, not a coordinate copy
Restoring the action (not merely its zeros): F=∂_l I_R and
δ(l)=−π+6 atan x. For Δ=p_*(s)−p positive near the fold, let
a=F_p>0, b=F_ll>0 at coalescence. The two clocks and their original
curvature-action difference obey
 l_±=l_* ± sqrt(2a/b) sqrt(Δ)+O(Δ),
 I_R(l_+)−I_R(l_−)=−(4a/3)sqrt(2a/b) Δ^(3/2)+O(Δ²).
At the fibre-continuum fold a≈59.1151,b≈694.2453; separation
half-coefficient ≈.412675, action-split coefficient ≈32.52705.
This is a caustic of the actual nonlinear variational problem,
not a putative catastrophe inferred from a plot. The two roots
have opposite signs of stiffness for the proper-clock degree of
freedom. Nothing here assumes that every other graviton direction has
been integrated or that the total path integral is an Airy function.

At p=.02 a single directed calculation encloses every s∈[0,1/9]
(including the whole tower of actual circles n≥3).
  smaller clock:  3.88320 < l_- < 3.88326, F_l between −64.17 and −62.46;
  larger clock:   3.938975 < l_+ < 3.93902, F_l between 9.10 and 9.15.
At s=0 the deficits are about −2.17332 and −.78338 radians, respectively.
At n=3 they are approximately −2.17363 and −.78333. The solutions
share every single 4D boundary length at each n. Their time-directed
axial 4D lengths are different. In the entire chamber at p=.03 there
is no prismatic solution for ANY n≥3. The near-axis x≤.06 is covered
by v≥1/3 and the analytic bound above, while x≥1/sqrt(3) has fixed
sign. On the remaining compact interval the companion script uses
directed enclosures, with strict monotone brackets only around the
two roots (or uniform positive signs for p=.03).
 It also directly bounds ∫_(l_-)^(l_+) F(l) dl for every n≥3:
   −0.010626 < I_R(l_+)−I_R(l_−) < −0.009634 .
The central estimates tend from −.01013354 at n=3 to −.01012820615
at fine circle. This is direct proper-time integration of the
original gravitational row, not independent normalizations of two
partition functions or two unrelated branches.

Directed script continuum-regge-killing-fold.py SHA256 289a7efc…;
it uses continuum-regge-killing-bipyramid.py. The intervals employ
the positive-integral representation of atanc, independent raw-angle
formula, bounded endpoint uncertainty and an outward interval sum.
ReggeKillingVacuumFold.lean ecede8de… checks the rational polynomial
sign and action-split algebra. The shape-space/angle/IFT proof is not
a claim of fully kernel-verified general nonlinear gravity.
