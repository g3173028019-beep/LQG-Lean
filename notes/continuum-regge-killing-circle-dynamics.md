[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A nonlinear one-Killing reduction from the genuine 4D Regge lengths, and a curved proper clock with no matter
This is a direct use of the consistent flat-prism realization of
continuum-regge-unreflected-shear-splitting.md. Rather than assuming
a 3D effective field equation, sum the true 4D actions as an entire
spacelike fibre is refined. Then solve an actual nonlinear vacuum
box, with nonconstant circle circumference and nonzero physical
curvature for every sufficiently subdivided circle. No semiclassical
state sum, generic four-dimensional mesh limit or extra matter field
is used. For background on the *continuum* one-Killing idea, compare
[Geroch, J. Math. Phys. 12 (1971) 918, DOI 10.1063/1.1665681](https://doi.org/10.1063/1.1665681).
The finite-prism formula below is calculated here, not quoted from that paper.

## Exact selected action on a 3D base of arbitrary tetrahedra
Let the positive marked circle circumference at vertex i be L_i, so
a single fibre segment has length L_i/n. The metric centre base
edge-square b_ij, the horizontal original square and the opposite
diagonal satisfy B_ij=b_ij+(L_i−L_j)^2/(4n²) and D_ij=B_ij+L_i L_j/n².
Base lengths match on faces; on each flat 3-tetrahedron K interpolate
L affinely. The cell is the flat 4-polytope −L(x)/(2n)≤y≤L(x)/(2n)
staircase triangulated as before. Work first with Euclidean base, or
Lorentzian 2+1 base with all base triangular faces timelike, outward
unit spacelike normals ν, and all squared tangent/induced-face Grams
bounded away from zero. For n sufficiently large the latter continue
to be timelike. All Lorentzian examples below are in this chamber;
the normal plane of a horizontal hinge is then an ordinary Euclidean
two-plane. Use real signed Regge turn angles, with the corresponding
boundary exterior terms. All time-dependent widths are allowed provided
these nondegeneracy conditions hold.

Vertical 2-hinges lie over base edges e=ij. Their summed area is
(L_i+L_j)|e|/2, their dihedral normals lie in the base, and their turns
are exactly the 3D base deficit/exterior turn δ_e. Horizontal 2-hinges
are above 3D triangular faces f. Put A_f=proper base area,
r_f²=1+g_f^(-1)(d_f L,d_f L)/(4n²), p_{Kf}=dL(ν_{Kf}).
Their induced area is A_f r_f. The outward fibre wall normal of the
upper sheet of K is proportional to (−∇L/(2n),1); the outward normal
of a vertical wall is (ν,0). Thus its true interior dihedral at the
horizontal hinge equals π/2−atan[p_{Kf}/(2n r_f)], obtained by taking
their normalized dot product. The lower sheet contributes identically.
There are four wedges for an interior f and two for boundary f. Therefore
the entire exact intrinsic-plus-exterior signed curvature action on the
circle of n cells is
 I_n = Σ_e ((L_i+L_j)/2)|e| δ_e
       + 2n Σ_K Σ_{f⊂K} A_f r_f atan[p_{Kf}/(2n r_f)] .
For a spacelike base edge choose the same continued boost/corner
convention in the 3D and 4D vertical terms. Vertical hinges over
timelike edges and all horizontal hinges of the example have ordinary
angle in their spacelike normal plane, so its Euler equation below
is independent of any fixed imaginary boundary constants.

For each individual tetrahedron, Σ_f A_f p_{Kf}=0 by the divergence
theorem for a constant tangent gradient (all normals spacelike in
the Lorentz chamber). This INCLUDES all base boundary faces. Therefore
 I_n = I_infty − (1/(12 n²))Σ_{K,f} A_f p_{Kf}^3 + O(n^−4),
 I_infty=Σ_e ((L_i+L_j)/2)|e| δ_e .
The horizontal shells do not vanish one by one, but their leading
mean-curvature term cancels; the cubic normal-gradient error generally
survives. The bound and its parameter derivatives of any fixed
order are uniform on compact subsets of the fixed nondegenerate base
shape space. Equivalently this is an analytic family in s=1/n² through
zero, by the Taylor series for atan(x)/x. Any isolated stationary
base/fibre solution of I_infty with invertible Hessian for its free
physical variables therefore extends to a nearby exact full-4D
stationary point of I_n with an O(n^−2) error. The nonsingularity is
not assumed below: the following example proves and measures it.

This weighted 3D Regge curvature is the discretization corresponding
to the smooth hypersurface-orthogonal circle metric g_B+L²dy²,
whose scalar curvature is R_B−2 L^−1 Δ_B L. This continuum identity
follows from Γ^y_iy=∂_i log L, Γ^i_yy=−L∇^i L; the divergence is
paired with the ordinary boundary term. It does not mean that any
bulk 3D base provided as data is a 4D solution.

## A genuine nonlinear four-dimensional vacuum with a measurable temporal response
Use the triangular Lorentzian base bipyramid with past/future apices
A,B and three equatorial vertices, triangulated by the three tetrahedra
incident at AB. The fixed *measured centre-base* boundary squares are
−3 for each apex/equator edge and +3 for each equator edge. At constant
L=1 this fills flat with the past and future lapse clock l=|AB|=4 and
equator circumradius 1. Set L_A=L_B=1, L_C=1+ε at all three equatorial
vertices, prescribing the corresponding full induced boundary data for
each n. The centre squares are intrinsic readouts B_ij−(ΔL)^2/(4n²)
from the original boundary. All base vertices are on its boundary.
Thus the only free centre edge is AB. All original opposite-sheet
diagonal rows vanish separately, and the n independently varied raw
clock edges give identical rows by circle translation. All remaining
original edges are boundary edges or their already solved diagonals.
This is why solving the one equation here really solves the full
Dirichlet equations on this 3n-tetrahedral-prism family.

At general l near 4 let r²=l²/4−3, the radius seen from the timelike
axis in each genuine embedded base tetrahedron. Its angle at AB is
φ=2 atan(t), t=√[3/(4r²−3)], and its deficit is δ=2π−3φ.
Only the vertical hinge over AB and the horizontal hinges over the
three AB-equator triangles can have an area derivative in l. The first
has total proper area l. For each horizontal triangle
 R²=r²+ε²/(4n²), A_h=l R/2,  A'_h=R/2+l²/(8R).
In the spatial two-plane the gradient of L points along the bisector
of the two equator vertices of that tetrahedron. Its component along
the outward normal of AB-C is −ε tan(φ/2)/r; the tangent derivative
along C is ε/r. Hence the actual horizontal deficit is
 −4 atan[ε t/(2nR)]. All these relevant 4D hinges are timelike, so
the same signed Schlaefli convention applies to all of them. The exact
vacuum clock equation is consequently
 δ−12n A'_h atan[ε t/(2nR)]=0,
or equivalently
 F(l,ε,s)= δ−6ε [1/2+l²/(8R²)] t atanc(√y)=0,
 y=ε²s t²/(4R²),  atanc(x)=atan(x)/x (value 1 at x=0).
There is no classical matter energy in this equation. The competing
terms are two distinct *gravitational* sectional curvatures of the
four-dimensional prism. Taking the naive base deficit zero would fail.

At ε=0, δ'(4)=6√3, so the flat root has a unique real analytic
nonlinear continuation jointly with s. Its measured clock slope
∂_ε l(0,s)=5/2 is independent of n, although curvature itself turns
on: ∂_ε δ(0,s)=15√3. The first resolution-dependent effect occurs
at cubic order:
 l(ε,s)−l(ε,0)=−(9/8)ε³ s + O(ε⁴ s)
uniformly 0≤s≤1/9 in a neighborhood of ε=0. Indeed the term in F
linear in s starts at ε³ t[(3l²/(16r⁴))+
 (1/2+l²/(8r²)) t²/(2r²)] at the flat radius; at l=4,r=1,t=√3
it is 27√3/4. Division by the nonzero δ' gives the coefficient.
For ε>0 and fixed l both the bracket and atanc in F strictly fall
with s; the proper clock increases under circle subdivision on the
monotone branch. This is not a formal claim about an off-shell probe.

## A finite-amplitude certificate simultaneous for every n≥3
At ε=.02 and s in the entire real interval [0,1/9], directed bounds
give
 F(4.04570)<−.00013030, F(4.04572)>+.00006178,
 7.17<∂_l F<16.81 on 4≤l≤4.06.
Thus for every n≥3 AND the exact dimensionally reduced limit there is
one root in this physical neighborhood, and the full nonlinear vacuum
has l in (4.04570,4.04572) rather than 4. The original timelike-hinge
deficit lies between .42173 and .42190 radians, rather than zero.
All simplex causal types are regular throughout: r²>0, 4r²−3>0,
mixed apex-equator boundary edges are timelike; base face AB-C and
all exterior base faces are timelike, with spacelike fibre direction
and small purely spatial gradients. As finite values, n=3,4,8 give
4.04571312125, 4.04571340878, 4.04571368603; n→∞ gives
4.0457137784553…. The interval proof of existence and order does not
depend on these separately computed decimals. Only the *circle* is
refined in this experiment; the base is an actual fixed coarse
bipyramid. A nonzero Regge rotation about its axis is not being
identified with a smooth pointwise curvature in the four-dimensional
continuum.

Verification: continuum-regge-killing-bipyramid.py SHA256 8e709655…
simultaneously encloses the entire s interval; atanc(√y)=∫₀¹du/(1+yu²)
gives 1−y/3≤atanc≤1, derivative in [−1/3,0], including y=0. Stock
ReggeKillingCircleBipyramid.lean 98321b7a… checks the selected scalar
normalizations and cubic-coefficient cancellation. The prism-reduction
derivation and transcendental interval proof are analytical/computational,
not reported as complete Lean kernel checking.
