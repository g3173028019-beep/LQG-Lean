[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two charged holes: which physical horizon harmonics and how much area?

This is a further consequence for the ACTUAL coupled conformal
Regge–Maxwell branch in continuum-regge-charged-throat.md. Work near
one nonextremal hole in a two-center, asymptotically flat,
time-symmetric Brill–Lindquist family. The initial slices are not
asserted to remain static. Let separation D be large. The isolating
shell below is fixed about that hole; no assumption about a common
outer horizon of the full binary and no global uniqueness.

**A limited literature correction.** Scott Fraser and Shaker Von Price
Funkhouser, [PRD 92, 104016 (2015)](https://doi.org/10.1103/PhysRevD.92.104016),
[arXiv:1509.03902v2](https://arxiv.org/abs/1509.03902v2), p.6, prose
immediately following Eq.(43), extrapolate the scaling of their
Legendre coefficient C_ni to D^(−2n). The explicit n=1 Eq.(43)
is correct. The n=2 extrapolation is not: for two identical neutral
holes with their α₁=β₁=α₂=β₂=1, in the same puncture-centered
isotropic polar coordinates,
  C₂=−5/(7D³)+O(D⁻⁴).
This affects neither their second-order area formula nor the energy
extremum principle they prove through that order. No claim that the
whole paper is overturned or that the corrected exponents/following
coefficients lack other literature precedents.

## Exact physical electric parameters for the initial data

Let r=|X|, r₂=|X−D e_z|. Choose a,b,a₂,b₂>0,
 U=1+a/r+a₂/r₂,   V=1+b/r+b₂/r₂,
 y=sqrt(UV),       L=U∇V−V∇U.
Then div L=0 outside the two sources. Since ΔU=ΔV=0,
 4y³Δy=2UV Δ(UV)−|∇(UV)|²=−|L|².
The previous genuine metric-weighted Maxwell/Regge existence theorem
applies to all fixed puncture-excluding domains, not only a spherical
single-hole geometry. Write u=1+a₂/D, v=1+b₂/D. The exact common-end
orientation electric charge enclosed around hole 1 is Q₁=av−bu,
not in general the bare difference a−b. This follows by evaluating
the continuum flux at small radius; the real finite RT Gauss flux
has precisely that value on any enclosing closed lattice surface.
Inverting the end with r'=ab/r gives inner asymptotic mass
M₁=av+bu (UV times the coordinate scaling becomes 1+M₁/r'+…).
The common-end ADM mass is a+b+a₂+b₂. These quantities give
M₁²−Q₁²=4abuv; they do not force this distorted throat's area to
equal the exact RN area associated to that pair.

## Direct angular check, including an independent equation check

For the equal neutral example y=ψ=1+1/r+1/r₂. Time symmetry makes
the apparent horizon a minimal surface. The exact graph equation
for φ⁴δ is H_flat+4ν·∇log ψ=0, Euclidean normal outward. At D=∞
the radius r=1 is a solution. The linearized graph operator on
r=1+ξ is (1−Δ_S²)ξ: the flat contribution is −(Δ_S²+2)ξ,
while 4(log(1+1/r))'' evaluated at 1 is +3. Tilt of the normal
has zero contraction with the radial background at first order.
This elliptic strictly positive operator gives a unique small
C^{2,α} graph by the analytic implicit function theorem on S².
The functional and graph solution are analytic in s=1/D near 0 and
the unique nearby graph is axisymmetric.

The neighbor's actual potential is Σ_{l≥0} s^{l+1} r^l P_l(cos θ)
with all derivatives converging in the shell. A single degree-l
source r^l P_l changes the mean-curvature equation at the round
sphere by
  4[(d/dr)(r^l/(1+1/r))]_{r=1} P_l=(2l+1)P_l.
Indeed at order m in s the highest possible angular degree is m−1.
Inductively all lower-order sources and solved graph coefficients
have this deficit of at least one. A product containing two or more
perturbative factors has maximal degree at most m−2, by angular
momentum addition; rotation-equivariant sphere derivatives and
contractions do not increase the total representation degree. This
also follows from coupling the corresponding smooth spherical tensor
harmonics. Pure radial background coefficients are rotation scalars.
The inverse 1−Δ preserves each harmonic degree. Hence at order l+1
the unique possible degree-l forcing is the linear neighbor term,
not products with the displaced monopole or dipole. For each fixed
l≥1 the coefficient in the normalization r=Σ C_l P_l is exactly
 C_l=−(2l+1)/[1+l(l+1)] D^{−(l+1)}+O_l(D^{−(l+2)}).
In particular C₁=−D⁻²+O(D⁻³) (their Eq.43), but C₂=−5D⁻³/7+O(D⁻⁴).

Independent check using directly the source's radial Eq.(38): insert
f(r,θ)=(1+1/r+λ r²P₂)² and r(θ)=1+c λ P₂ with the partial derivatives
of f taken BEFORE restricting r to the graph. In x=cosθ variables the
left-minus-right equation is
 (r+(1−x²)r_xx−x r_x)/(1+(1−x²)r_x²/r²)
 −x r_x+2(1−x²)r_x f_x/f−r(3+2r f_r/f)=0.
Its first λ coefficient is −(7c+5)P₂, giving −5/7 independently.
Terms from lower harmonics cannot enter this coefficient at D⁻³
for the reason just given. This comparison addresses their displayed
radial Legendre coefficients, not a choice of physical radial gauge
in which multipole orders might differ.

## Leading deviation of true local area from its inner-mass charged RN benchmark

For general a,b>0 define
 α=a/u, β=b/v, t=sqrt(αβ), S=α+β+2t, R=uv S.
Thus R=M₁+sqrt(M₁²−Q₁²) is the single-RN comparison areal radius,
t is its isotropic stationary radius with the *actual* ambient
constant fields included, and u,v,R,t depend on D. The slowly
varying external fields have gradients c=a₂ e_z/D², e=b₂ e_z/D²
at the first puncture; write p=c/u, q=e/v. Retaining u,v in the
formula is essential if resolving fifth as well as fourth powers:
 A_local=4πR²−4π(uv)² t⁴ [S/(S+2t)] |p−q|² + O(D⁻⁶).
For a=b=1,a₂=2,b₂=1 the departure from the exact RN benchmark
4πR² is −8π/(3D⁴)+O(D⁻⁵), not a discrepancy with a result stopping
at D⁻². The finite angularly distorted horizon is NOT replaced with
a coordinate sphere in this calculation.

Derivation: the area of a radial graph is
 ∫[rUV]² sqrt(1+|∇_S r|²/r²) dΩ.
For the spherical constant external fields F₀=rUV=uv r+av+bu+ab/r,
F₀(t)=R, F₀'(t)=0, F₀''(t)=2uv/t>0. Put r=t+ξ. The first-order
dipole of F=rUV is D₁(r)·n with n=X/r,
 D₁(r)=(vc+ue)r²+(bc+ae)r.
The intrinsic quadratic dipole term of F is r³(c·n)(e·n).
The minimizer's linear response in this channel is ξ=d·n. With the
constant, first-order (mean-zero), and higher terms removed, the full
second-order area divided by 4π/3 is
 |D₁(t)|²+2Rt³ c·e+2R D₁'(t)·d+(R F₀''+R²/t²)|d|².
Minimize in d, with strict positive denominator, before substituting.
Let A=sqrt α,B=sqrt β so that AB=t and (A+B)²=S. After factoring
(uv)² t², the minimized expression equals
 |(t+β)p+(t+α)q|²+2St p·q−[S/(S+2t)]|(2t+β)p+(2t+α)q|²
 =−3t² S/(S+2t)|p−q|².
The core independently checks the cleared polynomial componentwise.
Higher external harmonics begin at D⁻³, have vanishing linear
variation, and cannot couple a dipole and a different l in the
quadratic area at the rotationally invariant spherical reference.
Their squared total is O(D⁻⁶), as is the third-order remainder in
the small angular perturbation by elliptic IFT. All bounds are
uniform for a fixed nonextremal first hole and fixed second bare
parameters at large D. No claim for a degenerate Jacobi operator in
an extremal end.

## What physical areas and moments on the actual Regge lattices measure

The spherical reference is strictly stable. In a fixed thin collar
of r=t its nearby smooth minimal graph r_*(n) has a foliation by
r=r_*(n)+s whose outward mean curvature has the sign of s, with
|H_s|≥c|s| uniformly for large D. At D=∞ this follows directly
from F₀''>0 and the round sphere formula; continuity in C³ and H₀=0
give the same uniform derivative bound throughout a sufficiently
thin collar. If ν is the actual smooth unit normal field of these
leaves, div ν=H_s. For any separating surface in this collar bounding
region B toward the inside, with B_* the analogous region for r_*,
 A(Σ)−A(Σ_*) ≥ ∫(1_B−1_B*) div ν dV ≥ c ∫_(B△B*) |s| dV.
This follows by the divergence theorem since ν exactly calibrates the
normal ON the stationary leaf, and the indicator differences have
the respective signs on either side even if the competitor crosses
it. This yields least area in the specified collar, not merely
stationarity among coordinate-sphere or graph deformations.

Use the previous genuine discrete electrovac constraint on a larger
fixed domain containing that collar, with actual U,V boundary data
(and a hole excluding the singularity). The solved metrics uniformly
approximate the smooth metric to O(h) with constants uniform as
D→∞ on this local domain. The actual least separating area in the
collar therefore gives the preceding area formula up to an added O(h).
For a true Regge separator within O(h) of the infimum, div ν bounds
the weighted symmetric difference by O(h), hence its unweighted
volume by O(sqrt h) after cutting at |s|=sqrt h. To read the
multipoles without requiring a graph on the lattice, integrate the
oriented 2-form r P_l(cos θ) π^*dΩ (π radial), times (2l+1)/(4π),
on the separator. On the smooth graph this gives C_l exactly.
Its exterior derivative is bounded on the fixed collar, so Stokes
bounds the discrepancy by O_l(sqrt h) for every such competitor
represented as the boundary of a region. In particular h=o(D⁻⁶)
resolves the nonzero D⁻³ quadrupole in the actual periodic-free
Dirichlet geometric initial-data family. The puncture-centered radial
coordinate and axes are the specified reference chart, not a claim
of a gauge-invariant multipole under arbitrary reparametrizations.
Stock 5f18fb6b checks harmonic-pair coupling, angular order arithmetic,
the −5/7 rational check, charge identity and the sign-definite area
polynomial. The global geometric, elliptic, Fourier/angular and
variational arguments are analytic.
