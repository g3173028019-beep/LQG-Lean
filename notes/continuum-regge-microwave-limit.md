[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Same actual polyhedral high-frequency gravity train: a refocused scalar packet and a locked classical beam

Fixed physical interval T, N periods of duration ε=T/N, half-period
d=ε/2, flip strength g>0 fixed. In *each* period use true null solder
functions +f_h, −2f_h, +f_h at its start, middle, end (coincident
endpoint cuts add). f_h interpolates f(X)=g(x²−y²)/2 on the same
transverse pitch h in every cut. Between cuts the spacetime is flat.
The signs and actual cell interpolation are physical junction data,
not a formal Taylor kick. This is a selected high-frequency family
different from the fixed smooth-profile convergence theorem.

1. All actual tidal curvature components tend distributionally to
   zero in the fixed Brinkmann identification, on every angular path.
2. At h=o(ε) actual initially parallel geodesic separations instead
   tend to cos(gu) times initial separation. Resolved quadratic rays
   see an effective isotropic focus, not a vanishing tidal force.
3. If ε≪h≪sqrt(ε), the SAME true discrete geometry has a rigid
   stroboscopic parallel beam for tile-interior initial positions,
   but its FIXED-frequency scalar wave evolution still converges to
   the refocusing isotropic oscillator. This gives an explicit
   order-of-limits distinction within a single construction; not an
   assertion that an eikonal limit on smooth fixed geometries fails.
The general vacuum high-frequency effective-matter phenomenon is
established in the literature; compare [Luk–Rodnianski, arXiv:2009.08968](https://arxiv.org/abs/2009.08968).
Here the microstructure, detector locking and wave transfer are computed
for these specified gluing data. Finite polyhedral cuts have crease
Ricci; only their ideal quadratic trace-free counterparts are exactly
vacuum impulses.

## Curvature, exact transfer, and a physical null-dust comparison

As in continuum-smooth-wave-train.md, the actual tidal distribution
is −(transverse Hessian f_h) times the signed temporal impulse comb;
both signs and the middle factor −2 matter. Pair with any compact
C⁴ test of time and screen coordinates. Spatial integration by parts
pairs the locally bounded actual f_h with the transverse second
derivative of the test, and each period applies its *centered second
difference in time*. This is O(ε²) per cell and hence O_T(ε) overall,
uniformly in h≤1. Thus even nonzero Weyl components have zero weak
limit in this Brinkmann description. It does not commute with
propagating a detector through all the impulses.

Write v=dX/du, D_d:(X,v)↦(X+dv,v), and along one coordinate
L_g:(x,v)↦(x,v+gx). For the true quadratic reference the period map
L_g D_d L_(−2g) D_d L_g is exactly
  M_g = [1−2d²g²,       2d(1−dg)    ]
        [−2d g²(1+dg),  1−2d²g²    ].
Use M_−g on the other coordinate. Both have determinant one and trace
2(1−2d²g²). From v₀=0 their exact stroboscopic positions are
x_j=x₀ cos(jα), y_j=y₀ cos(jα), α=2 arcsin(dg), dg<1, by the
second-order recurrence. For Nε=T fixed this approaches cos(gu)
at all period ends at O_T(ε²); velocities within each period have
bounded nonvanishing micromotion. Continuous positions differ O(ε)
from their values at nearby stroboscopic times. The matrix's first
order generator [[0,1],[−g²,0]] is isotropic across the two axes;
focusing is quadratic in g despite zero mean impulse.

For a true PL cut, its actual refraction velocity differs from the
reference lens on the SAME initial data by at most C g h everywhere,
including either choice at a crease. The full-period state map thus
has O(h) error at the same data, because it contains only three
bounded kicks. The reference whole-period matrix, unlike a single
kick, has norm ≤1+C_g ε. Telescoping therefore gives ≤C_T h/ε
after all periods. This proves the actual ray observation at h=o(ε).

For the IDEAL trace-free quadratic impulsive metrics a genuine Rosen
coordinate chart clarifies what the comparison measures. The parallel
Jacobi matrix E_ε(u) has E(0)=I, E'(0−)=0, is continuous with at
most bounded slope jumps in each finite cell, and the above calculation
gives E_ε→cos(gu)I uniformly before the first focus. The Wronskian
EᵀE'−E'ᵀE remains zero including at symmetric kicks, so these are
actual wave-adapted coordinates: X=E Y, v=V+YᵀEᵀE'Y/2 has Rosen metric
−2du dV+dYᵀ EᵀE dY. Restricted to T<π/(2g), this converges uniformly
to −2du dV+cos²(gu)dY². Direct curvature of that smooth limit gives
R_uu=−2(cos gu)''/cos gu=2g², all other Ricci zero, scalar curvature
zero. Thus its effective null flux is T_uu=g²/(4πG) in Einstein
normalization. This is not the weak Brinkmann Riemann limit, nor an
identity of every PL metric in Rosen coordinates: the finite PL
congruence is not linear in arbitrary initial screen displacements.
The resolved PL finite-aperture separation is the material comparison.

## Exact locked ray branch, not a numerical resolution heuristic

In the interior of ANY one tile let w be the constant gradient of
f_h there. The actual successive velocity jumps are w,−2w,w while
the orbit stays in that very tile. A ray starting at rest travels
to X₀+d w during the first half and back to the same X₀ by the end
of the second. Its post-cut velocity is exactly zero. If X₀ and
X₀+d w lie in the tile interior, the straight segments remain there;
induction gives *exactly the same history for all N periods*. This
also specifies the treatment of coincident +f_h at adjacent ends:
one may split it into two equal junctions with a zero drift between.
On any compact initial detector region, |w|≤C_g,R. At ε/h→0 the
exceptional initial strip within C ε of a grid side has area fraction
O_R(ε/h) on bounded boxes. Thus for almost all in measure of the
initially parallel ensemble the stroboscopic dynamics are the identity,
not the oscillator. For prescribed 0,e₁,e₂ take h=1/n³ and grid
offset (−h/2,−h/2); they are all exact tile centers. N=n⁴,
ε=T/n⁴ meets the strict interior test eventually. Their signed
screen area is exactly one at every period end however large n.
The choice of those fixed rays is not essential to the locking.

## Quantum scalar transfer on that very same branch

For κ>0 fixed, mass μ≥0, the genuine scalar null junction and flat
propagator derived in continuum-regge-scalar-wave-diffraction.md are
M=e^{iκ f(X)} and D=e^{−id H₀}, H₀=(P²+μ²)/(2κ), P=−i∇.
The exact IDEAL one-period map is
 M D M⁻² D M = e^{−id H₋}e^{−id H₊},  H_±=M^∓¹ H₀ M^±¹.
With G=diag(g,−g), H_±=((P±κGX)²+μ²)/(2κ). In the half-sum the
whole anticommutator of P and X cancels (no ordering drift), giving
 H_eff=(P²+κ²g²|X|²+μ²)/(2κ).
For a Schwartz packet the ideal product minus e^(−iε H_eff) per
cell is O(ε²) by the strongly differentiable quadratic evolutions
through order two. Telescoping on the smooth effective orbit, whose
weighted-derivative seminorms are bounded by oscillator rotation on
[0,T], gives O_T,ψ(ε) total. Density and unitarity extend to L².
The true +f_h versus f multipliers differ in OPERATOR norm by
C κ g h², the −2 cut by twice that. Consequently the actual error
versus the ideal train is ≤C T κ g h²/ε without any unbounded
gauge-derivative assumption. At h²=o(ε) the real scalar therefore
converges strongly to the isotropic oscillator. This is a sufficient
resolution condition for the quantum train, not claimed necessary.

In particular N=n⁴,h=n⁻³ makes the actual quantum limit the oscillator
even while the preceding true geodesics stay locked. Put T=π/(2g):
apart from the mass and Maslov phase the limiting scalar map is the
scaled two-dimensional Fourier transform. Choose a normalized incoming
Gaussian with each coordinate variance σ², momentum variance 1/(4σ²);
the limiting outgoing probability in every fixed detector disk is
that of the centered Gaussian of coordinate variance
1/(4κ²g² σ²), which is much narrower when κgσ²≫1. The conclusion
about disk probabilities uses bounded projectors, not an improper
deduction of unbounded moment convergence from L². Unit total
probability and the κ sign are preserved. This is a matter-probe/
ray order-of-limits result on given microscopic gravitational cuts,
not a proof of general Regge/EPRL-to-GR dynamics. Stock 7aec00e1
checks the genuine alternating-lens matrix, arbitrary-step position
recurrence, exact all-period locked branch, and canonical mean symbol;
the metric, PDE and limiting joins above are analytic.
