[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Entire angular susceptibility of a nonextremal charged throat, and the neutral binary's first genuine area deficit

Continue the actual Einstein–Maxwell initial-data/least-collar-area
construction of continuum-regge-two-hole-horizon-response.md. This
computes the *shape-minimized* second response of a spherical
nonextremal throat to all regular external harmonic perturbations,
not just to another monopole or to a dipole displacement. For each
degree l≥2 every nonzero pair of applied harmonic modes strictly
reduces the optimized local area relative to the inner-mass/charge RN
benchmark. At l=1 exactly one combination is invisible to second order.
In particular, even for equal neutral Brill–Lindquist holes, where the
entire dipole-area term VANISHES, the true first area deficit is
 A_local −64π(1+1/D)²=−128π/(35 D⁶)+O(D⁻⁷)
in the same bare-length-one units as the −5/7 quadrupole result. Actual
finite Regge areas have an additional O(h) error; taking h=o(D⁻⁶)
resolves the strictly negative deficit. This does not overturn any
second-order assertion of [Fraser–Funkhouser](https://arxiv.org/abs/1509.03902v2).

## All partial waves of the physical second variation

Use U=a/r+u+…, V=b/r+v+…, a,b,u,v>0. Define A=√(a/u), B=√(b/v),
t=AB, S=(A+B)², R=uv S (RN comparator). Apply one real spherical
harmonic Y of degree l≥1 in the exterior fields:
 δU=u p r^l Y,  δV=v q r^l Y.
Write λ=l(l+1)/2, and temporarily allow p,q to denote their small
real amplitudes. At the sphere r=t the linear changes of rUV and
of its r derivative are (uv)t^l[(t+B²)p+(t+A²)q]Y and
(uv)t^{l−1}[((l+1)t+l B²)p+((l+1)t+l A²)q]Y, respectively.
The intrinsic quadratic term of rUV is uv pq t^{2l+1}Y². A radial
graph perturbation dY has unperturbed quadratic stiffness proportional
to RF₀''+λR²/t², with F₀''=2uv/t. This uses the actual Dirichlet
angular energy ∫|∇Y|²=l(l+1)∫Y². Minimizing the quadratic functional
in d gives the area correction
 (uv)² t^{2l} (∫Y²) Q_l(p,q),
 Q_l=[(t+B²)p+(t+A²)q]²+2St p q
  −[S/(2t+λ S)] [((l+1)t+l B²)p+((l+1)t+l A²)q]².
Harmonics in different degrees or orthogonal magnetic components
do not mix. The elliptic graph IFT justifies termwise second variation
on smooth finite perturbations and its application to a convergent
multipole series on fixed collars.

The sign is not immediate if the graph is replaced by coordinate
spheres. Put d_l=4t+l(l+1)S>0 and let N be the 2×2 matrix of d_l Q_l.
Its (1,1) entry is exactly
 −B² S [A²(l+1)(l+2)+2AB(l−1)(l+2)+B²l(l−1)]<0,
and N_22 interchanges A,B. Direct reduction gives
 det N=t² S³(l−1)(l+2) d_l.
Both formulas are independently verified by the stock kernel; no
charged positivity assumption other than nonextremal a,b,u,v>0.
Thus every l≥2 is strictly negative definite. At l=1 the null
combination is p=q and Q₁=−3t² S/(S+2t)(p−q)², as found independently
in the binary note. This is a susceptibility at fixed spherical
monopoles, not an all-matter Penrose inequality on unrelated data.

In the neutral spherical background A=B=√t these eigenchannels simplify:
 Q_l=−2t²{[(l−1)(l+2)/(1+l(l+1))](p+q)²+(p−q)²}.
A common gravitational dipole acts to this order as a shift of the
surface, not an area change. The corresponding charge-difference
dipole survives, while both higher angular channels survive.

## Equal neutral two-hole test

For a=b=a₂=b₂=1, u=v=1+1/D and t=1/u. The neighbor's two harmonic
series are equal; p_l=q_l=D^(−l−1)/u, Y=P_l(cosθ). All linear terms
integrate to zero. The full dipole quadratic vanishes for every D.
The quadrupole quadratic is
 (uv)² t⁴ (4π/5)[−2t² (4/7)(2p₂)²]
 =−128π/(35 u⁴ D⁶).
At order D⁻⁶ a cubic dipole could in principle compete with this.
It is identically zero by parity: reflecting X↦−X leaves the area
and reference collar invariant and reverses all dipole amplitudes.
No other cubic term begins before D⁻⁷, no quartic before D⁻⁸; no
quadratic cross of different degrees survives. Analyticity of the
area-minimizing graph gives the displayed first physical deficit
after restoring R=4u. At the same bare parameters the companion has no
electromagnetic charge, so claiming the earlier D⁻⁴ formula was a
nonzero universal leading effect would be incorrect.

As a small independent sanity check, minimization of the original
unexpanded exact area over six Legendre coefficients with 48-point
Gauss–Legendre quadrature gave D⁶(A−64πu²)≈−8.006,−9.560,−10.467
for D=16,32,64 (predicted large-D −11.48925); direct D³C₂ at those
values is −0.512,−0.603,−0.656 (predicted −0.714286). These finite
truncations are not the proof. Strong area convergence for actual
coupled Regge initial metrics is the earlier analytic existence and
calibration argument, uniformly on the isolating collar. Core dc34e88f
checks the nontrivial general determinant, diagonal factorization,
both neutral channels and the rational quadrupole coefficient.
