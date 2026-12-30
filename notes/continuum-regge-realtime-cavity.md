[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Real-time vacuum response of a 4D Regge cavity: a finite gravitational memory and the geometric stability switch
The refined direction here is **physical timelike proper time**, not the
spacelike circles of the preceding work. No matter probe is added. A
Dirichlet timelike wall can change an interior spatial distance even when
all its clocks agree again at the end, with an exact finite-step driven
solution at first order and fixed-amplitude nonlinear evolution upon refinement.
The dynamical coefficient changes sign exactly at the spatial Delaunay flip.
Flipping this very coarse spatial triangulation gives a measurable disagreement
even after arbitrarily fine time-refinement. This is a test of the original
4D regulator, not a claim that smooth Minkowski gravity has a growing mode.

## Original Lorentzian length data with a clocked timelike wall
The spatial 3-ball is a triangular bipyramid with central axis between the
two boundary apices A,B, and three boundary equatorial vertices C. Use the
three spatial tetrahedra incident to AB. Normalize the equator circumradius
in the initially flat 3-geometry to one, so the equatorial side is e=sqrt(3).
For a chosen initial spatial axis l0>0 fix all six squared apex/ring rods
to b0=1+l0²/4; the spatial boundary rods stay fixed at every proper time.
Make the *interval*, not a time circle, into n steps of size d. Staircase
triangulate each base tetrahedron times a time step, 12 genuine Lorentzian
four-simplices per step. The physical lapse of each cap is one; at each
equator vertex it is 1-p_j. Original vertical squared edges are -d²L_i²,
and each slanted boundary square over ij is the fixed spatial boundary
square minus d²L_iL_j. The common spatial boundary on each sheet is thus
identical from both directions. At zero drive the whole background is a
particular literal region of Minkowski spacetime. For sufficiently fine
steps all required spacelike/timelike subsimplices are non-null with
uniform margins in a frame where the short timelike direction is divided by d.

In each step the two consecutive interior spatial AB squares are a=l² and
a'=(l')²; the free internal diagonal over AB has square b. There are no
other free original edges. A Cauchy experiment prescribes the initial
spatial length and its canonical momentum, not an independent final spatial
metric; the late induced spatial metric is measured. Stationarity of b
and matching successive endpoint momenta are exactly all interior length
Euler equations. The measured l is also the shortest intrinsic spatial
distance between the marked apices: each spatial tetrahedron has an affine
global height from -l/2 to l/2, with equator at zero and unit spatial
gradient. These heights glue on each AB-C face. The height difference
bounds the length of every spatial path below and the central edge attains it.

## Direct original Hessian, before any time or large-n limit
At the undriven flat background let l=l0. In proper-length units set
 K=3 sqrt(3) l(4-l²)/16,    F_l=-3 sqrt(3) l/2,    G=K/(l² d).
The exact single-step original Hessian in (a,a',b) is
 [ [G/2+dF_l/(8l²),0,-G/2],
   [0,G/2+dF_l/(8l²),-G/2],
   [-G/2,-G/2,G] ].
This is derived by direct symbolic summation of the twelve actual
Lorentzian simplex angle-area derivatives in continuum-regge-realtime-cavity.py,
not from an effective oscillator. Per spatial sector the base points are
(±l/2,0,0),(0,1/2,±sqrt(3)/2). With rescaled time coordinate ±1/2 the
inverse Gram is T^-T diag(1,1,1,-1/d²) T^-1. For each triangle put
s=sum(z)^2-2 sum z² in its three signed squared edge lengths, and for
the two opposite barycentric normals let m=Ng^-1N^T, nu=Ng^-1.
At zero bulk deficits the sum uses 6|V_4| times
  partial_i log|s| [nu_a H_j nu_b^T -
    (m_ab/2)(nu_a H_j nu_a^T/m_aa+nu_b H_j nu_b^T/m_bb)] .
This is the actual signed Lorentzian Schlaefli form: in continued
Euclidean variables partial A/sqrt(det m_pair)=6V partial log(A²);
dividing the analytic Euclidean action by i gives positive real |V_4|
in this expression. Regular spacelike hinges have signed boosts, timelike
hinges rotations, not unsigned Euclidean cosines for both types.
For the angle convention compare [Asante, Dittrich and Padua-Argüelles](https://arxiv.org/abs/2112.15387)
and [Sorkin](https://arxiv.org/abs/1908.10022). In the cut step the
zero-drive horizontal boundary exterior turns likewise vanish around
the free end AB; prescribed lateral corner areas have no free derivative.

Away from l=2 stationarity sets the raw diagonal perturbation to the
arithmetic mean of the two raw horizontal perturbations. Transforming to
proper length gives the actual twist -U_12=K/d; the endpoint force
change for a common proper variation is dF_l/2 on each side. The two cap
clocks and side clock are independent actual rods, not an arbitrary
proper-time coordinate choice. To check the source coefficient, on a
uniform step of equal clocks let r²=b0-l²/4 and T=e/sqrt(4r²-e²).
The fine-time constant-geometry row V_l=delta+p A is obtained from the
weighted spatial action V=sum_e [(L_i+L_j)/2]|e|delta_e; this is the
thin-prism curvature and boundary exterior sum. The explicit derivatives are
 delta=2pi-6 atan T,    A=6(1/2-l²/(8r²))T .
The sign before l² is now MINUS because the base is a Riemannian spatial
slice. Equivalently each horizontal AB-C proper triangular area has
derivative r/2-l²/(8r) at p=0 and the two signed half-slab turns give the
same coefficient. At the initially flat configuration r=1, T=sqrt(3).
Both endpoint mixed source derivatives are exactly d A/2 even at finite d:
the horizontal-area correction starts at p² and the normalized angle
correction atan(z)/z or atanh(z)/z likewise has no term linear in p.
On each equal-clock segment b=l²-d² solves its own row identically for
all l,p, so eliminating this true diagonal introduces no unknown source
term. At this background K=l A/4 and delta'=F_l.

## Actual nonlinear Cauchy evolution on every sufficiently fine time step
The fixed-amplitude statement does not follow by simply iterating the
linear Hessian. Here is a local nonlinear regularization construction.
Start with the Riemannian spatial base and positive Euclidean fourth
direction and the very same twelve simplices. Write the end length
l'=l+zv, intermediate square b=l²+z²+zw and divide the intrinsic
cut-segment action by its step z. This Euclidean function E(z,l,v,w,p)
extends holomorphically near z=v=w=p=0 on a fixed tube about the given
nondegenerate flat base. In detail, for each simplex divide its repeated
vertical vector by z before forming the Gram. All resulting scalar
products are analytic because the two long squares joining a repeated
pair to any third vertex differ by O(z); the leading spatial tetrahedron
is nondegenerate. A varied vertical triangle has squared area z² times
a nonzero analytic factor; its derivative in a long square is regular
since the its two long squares agree at z=0. A nonvertical triangle has
nonzero limiting area. A face normal opposite either repeated vertex
is O(1/z), others O(1). For two large normals use the sine of the actual
dihedral, proportional to area/(volume*normal product)=O(z), and select
asin or pi-asin; otherwise the normalized sine is nonzero. The Schlaefli
gradients E_v=2(l+zv)L_a' and E_w=L_b extend, with the genuine
equal-end baseline given by the finite weighted length-deficits and
sum of z^-1 atan(z p_normal/(2 r_face)) terms. Integrating the gradients
on a short straight path supplies E itself. This is the same finite
regularization proof as the spacelike note but with a positive spatial
base; in particular no timelike-base instability is transplanted.

In Lorentzian variables set the free b=l²-d²+d w and l'=l+d v. Then the
real signed cut-segment density is Re E(i d,l,-iv,-iw,p), modulo
fixed lateral boundary corner constants. Indeed vertical squared lengths
and diagonal tilts have their timelike signs, areas of timelike faces
continue as i times proper area while horizontal spacelike faces contribute
the actual continued signed rapidities after dividing the original action
by i. The undeformed slab is Minkowski; the two-cone internal hinge
counts stay fixed throughout the small phase tube. On cut spacelike
surfaces use the half-turn exterior prescription so adjoining proper-time
segments glue. In particular no branch-switch through a null hinge is
taken in the real domain. This gives real analytic regularity in the
physical variables down to d=0 with O(d) convergence of each fixed
number of derivatives. The preceding independent Lorentzian-rational
matrix checks the relative kinetic and force signs without relying on
a guessed Wick sign.

The scaled b Hessian is dG=K/l² nonzero when l0!=2. Eliminate that
diagonal on a common tube by IFT, obtaining the true reduced density
S_d(l,v,p), which has Legendre twist S_0,vv=K (either sign is allowed)
and S_0,v(l,0,p)=0. The latter follows from the two equal end forces
on the uniform tilted segment, each of order d. The exact measured
variational time update is
 pi=S_{d,v}-d S_{d,l},     l_new=l+d v,     pi_new=pi+d S_{d,l}.
Uniform IFT solves v, and the update is a consistent O(d²) local
approximation of the genuinely nonlinear field derived from S_0:
 pi=S_{0,v}(l,ldot,p), pidot=S_{0,l}.
Discrete Gronwall on any specified compact time interval on which the
solution stays in this tube gives O(d) convergence of physical length,
velocity and momentum, including first source derivatives. For initial
data sufficiently close to rest and small fixed drive on the chosen
finite interval all such solutions exist; sensitivity grows with time,
and there is no uniform claim for unbounded times on the unstable
branch. This is an actual fixed-amplitude physical-time continuum, only
the spatial mesh is held fixed.

## Measured memory, with an exact finite-step cross-check
About l0=1, at rest, the true linearized core length x=l-1 obeys
 x''+(8/3)x=4p(t),   omega=sqrt(8/3).
In general omega²=8/(4-l0²), and the forcing coefficient is 4/l0.
For p=u sin(omega t) over one complete period T=2pi/omega, the two apex
and all equator clocks accumulate exactly equal proper times in the
whole experiment. The drive is also zero at both ends. Nevertheless
 x(T)=-(3pi/2)u+O(u²),    ldot(T)=O(u²).
This is a nonzero proper spatial distance memory with actual drive,
not a Fourier coefficient of prescribed metric data. Its intrinsic
spatial angular deficit at AB is +(9pi sqrt(3)/4)u+O(u²). The cavity
may subsequently ring. If all boundary data must agree on open initial
and final collars, use sin³(omega t) on the driven interval and zero
outside: the source is C², both accumulated times still agree, and the
immediate post-drive length coefficient is -9pi/8. The prefix collar
is completely flat and fixes the same genuine initial data.

There is also an unextrapolated exact discrete check. Set theta=2pi/n
and choose d=2sin(pi/n)/omega; its proper period tends to the SAME T.
The raw Hessian and source split give exactly, on interior time slices,
 x_(j+1)-2cos(theta)x_j+x_(j-1)
    =4d² u cos(theta/2) sin(j theta)
for midpoint sine driving. Since the left side on j cos(j theta) is
-2sin(theta)sin(j theta), at x_0=0 the true linear endpoint is
 x_n/u= -4n sin(pi/n)/omega²
for every sufficiently fine such grid. The second free homogeneous
solution sin(j theta) vanishes at both endpoints, independently of
initial-momentum convention. For fixed small nonzero u the nonlinear
Cauchy theorem gives the corresponding limiting length memory by smooth
dependence, not just an iterated source-derivative/refinement limit.

## Where this real-time model stops being stable, and the spatial comparison
For initial flat geometry of any l0, the real-time principal
coefficient K changes sign at l0=2. Below this value small homogeneous
core perturbations oscillate; above it the genuine linear growth rate
is sqrt(8/(l0²-4)), e.g. sqrt(2/3) at l0=4. At l0=2 the complete raw
slanted row and its two mixed entries are precisely zero at EVERY fine
time step, even though all adjacent four-simplices are nondegenerate.
The horizontal mass survives. This is a degeneracy of the linearized
Cauchy problem, not a proof of a continuous family of nonlinear vacua.

Geometrically l0=2 means all five spatial vertices are co-spherical.
At cap height a=l0/2, the circumsphere through A,B and two equators
has equatorial centre coordinate s=1-a² along their bisector. The
power of the opposite equatorial vertex is (1+s)²-(a²+s²)=3(1-a²).
Hence the central-edge triangulation is strictly Delaunay exactly on
the oscillatory side. More than one local shape having correct signature
does not guarantee a stable gauge-invariant length readout on a coarse
non-Delaunay spatial mesh.

For an independent comparison, make the alternative spatial 3->2 flip:
two tetrahedra meeting on the equatorial triangle, NO central edge AB.
Every spatial edge is then on the physical lateral boundary. Product
staircases add only edges projecting to existing edges or vertices;
thus *all* original 4D edges are already fixed by the SAME driven wall
rods and lapses. There are no interior edge equations to violate.
Every induced spacelike slice is the same pair of Euclidean tetrahedra,
so its shortest marked apex distance is exactly l0 for every such drive,
at every time resolution. The initial flat cavity, the physical
initial intrinsic geometry and the driven lateral boundary agree;
the final interior slice is an observable, not prescribed to agree.
The three-tetra Dirichlet cavity at l0=1 instead has the -3pi/2 memory
above with exactly the same wall data. This difference survives taking
physical time steps to zero: time refinement alone cannot establish
spatial Pachner independence or smooth 4D Einstein recovery. No
general stability criterion for every Delaunay mesh is asserted.

Status: direct Lorentzian signed Gram numerator contraction
continuum-regge-realtime-cavity.py b7318a57... proves the stated full
matrix symbolically for arbitrary l0,d in the causal chamber. Stock
Lean ReggeRealtimeBipyramid.lean 0794c9a9... checks slanted elimination,
empty-sphere power, the resonant forcing identity in any commutative
ring, and uniqueness of the actual driven recurrence at every step.
Nonlinear local existence and time-refinement are analytic, not claimed
as a complete nonlinear kernel proof.
