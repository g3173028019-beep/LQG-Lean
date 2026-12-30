[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual coupled Regge–Maxwell initial data: conserved charge and a charged throat

Take the same three-dimensional, shape-regular Freudenthal domains,
physical conformal edge lengths and boundary convention as in
continuum-regge-schwarzschild-throat.md. The metric is solved, not set
equal to its continuum sample. Now charge is carried by ACTUAL
conserved fluxes on tetrahedron faces, and its gravitational source
comes from the *true metric Maxwell field energy on each tetrahedron*,
not a prescribed nodal R^{-4} source inserted after varying gravity.
Time symmetry, zero magnetic field and zero Poynting momentum are
assumed. Work in G=1 electrogeometric conventions R³=2|E|².

On any fixed puncture-excluding domain with smooth positive
nonextremal Reissner–Nordström data, the conformal variation of
E_Regge+∫|E|²dV has an exactly stationary branch in EVERY free vertex,
and Gauss' law is exact in EVERY tetrahedron. The limiting least
separating area is 4π(M+sqrt(M²−Q²))², and read with its actual flux
it recovers M. The extremal single and same-sign multicenter
Majumdar–Papapetrou data also solve this construction on such domains;
there the single throat is approached down an infinite physical end,
not at a positive isotropic radius. Smooth comparisons:
[Bibi–Clifton–Durk, arXiv:1705.01892, isotropic RN comparison](https://doi.org/10.1007/s10714-017-2261-4)
and [Hartle–Hawking, CMP 26 (1972) 87–101](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-26/issue-2/Solutions-of-the-Einstein-Maxwell-equations-with-many-black-holes/cmp/1103858037.full).
This is the explicit time-symmetric variational initial-data
discretization below, not the full spacetime Einstein–Maxwell dynamics.

## Genuine magnetic-free Maxwell field with exact flux conservation

Let L(X) be the conserved reference electric VECTOR DENSITY in flat
Cartesian coordinates, smooth with div L=0 on Ω. For single charge
L=Q X/|X|³. Prescribe each oriented face flux b_F=∫_F L·n₀ dA₀
with a common sign convention on neighboring tetrahedra. Four face
values determine a unique reference Raviart–Thomas zero-order vector
density L_t=w_t+t₀ X on each tetrahedron. Its normal component is
constant on every plane face and its net outward flux is 3t₀|t|₀
(the stock tetra_gauss checks the exact signed area vectors).
Gauss' theorem for the prescribed flux gives t₀=0; the constant
w_t is determined by any three independent face normals, and their
shared-face normal traces really agree, not only their signs.
w_t approximates the smooth L uniformly to O(h) by the three normal
averages and fixed reference shape regularity. In the ACTUAL constant
edge metric g_t(y) on that affine simplex set E_t=w_t/sqrt(det g_t).
Then i_E dV is precisely the reference flux 2-form. Thus Gauss' law
and electric charge are exact in the physical metric, including at
all interior facets. The sum of face fluxes on any closed oriented
union-of-triangles separator is exactly 4π times the enclosed Q. A
general homologous Lipschitz separator gives the same flux by the weak
divergence theorem (or splitting into tetrahedral pieces);
outside a small grid-aligned inner hole there are no free charges.
The field's exact positive physical energy is
 J_h(y)=Σ_t |t|₀ (w_tᵀ g_t(y) w_t)/sqrt(det g_t(y)).
It varies with the genuine physical Gram metric from the six solved
edge lengths, with b_F held fixed. Uniform scaling y↦c y multiplies
this functional by c^−2, in contrast to c² for E_Regge. Its target
density for a smooth conformally flat metric is |L|²/y².

## Local consistency and solvability after coupling, not an assumed continuum source

Retain the independent Möbius/Regge calibration and coercivity proof
of the preceding Schwarzschild note. For smooth sampled y,L, let
F^J_i=∂J_h/∂y_i. Then
 F^J_i=−2h³ |L(x_i)|²/y(x_i)^3+O(h⁵).
Indeed the finite star sum is h³ times an analytic function of local
vertex samples and the finitely many oriented normal means of L.
The RT reconstruction of those means costs a fixed shape constant.
Each incident simplex is paired with its central reflection in the
same Freudenthal star; after extracting h³, replacing h by −h just
permutes the summands. Coordinate tensor contractions are invariant:
an induced sign of the reflected vector has no effect on its quadratic
energy. The first odd Taylor terms hence cancel. At uniform y and
constant L all vertices are translation-equivalent. For a periodic
cell, J_h per vertex is exactly h³ |L|²/y²; varying all vertices
at once and dividing by their number therefore gives exactly the
stated derivative coefficient at each one. The finite Taylor argument
also holds after a smooth constant shift y↦y+c. No Maxwell energy
term has been mass-lumped in this calculation.

The total F_i=∂(E_Regge+J_h)/∂y_i is thus
 h³[−8Δy−2|L|²/y³]+O(h⁵).
For every smooth positive solution of
 4y³ Δy=−|L|²,    div L=0,
including the explicit data below, this is O(h⁵). The TRUE nonlinear
system can be solved: compared to the previous Schwarzschild Hessian,
each Maxwell off-diagonal entry is O(h³) (bounded reference data,
positive y, and shape-regular g); its difference contribution changes
the first-difference coercive bound only by O(h²)||v||₁². At the
sampled point its row sum is +6h³ |L|²/y⁴+O(h⁵), by the preceding
constant-shift derivative. The leading contribution is NONNEGATIVE.
In the ball ||e||₁≤Ah² the perturbation of the row sum is
O_A(h^{9/2}), by smoothness in nodal values and the
O_A(h^{3/2}) nodal inverse bound. The purely geometric row and edge
bounds of the prior proof still apply without alteration. This gives
a uniformly strictly coercive Hessian in that ball and, from the
actual sampled residual, a strictly inward energy descent on its
boundary. The interior minimizer is the exact nonlinear stationary
solution, unique locally. The same energy, nodal and discrete gradient
errors O(h²), O(h^{3/2}), O(h^{1/2}) and O(h) metric bilipschitz
comparison follow. E_t→y^−6 L uniformly on fixed domains. The Gauss
law is not obtained only in the limit. One has chosen the conformal
Hamiltonian constraint discretization (variation of E_Regge+J_h
instead of varying all edge lengths in a three-dimensional Einstein
action); in the continuum this is precisely the electrovac Hamiltonian
constraint at K_extrinsic=0. The matter-free momentum constraints have
no extrinsic or Poynting source here.

## Horizon/charge readouts and the different extremal endpoint

For |Q|<M put B=(M²−Q²)/4>0, s=sqrt(B),
 U=y²=1+M/r+B/r²,     L=Q X/r³.
The identity 4y³Δy=2UΔU−|∇U|² gives exactly −Q²/r⁴; the core clears
its denominators and checks every coefficient. This is the actual
time-symmetric RN spatial metric in isotropic radius. With s inside
the domain as an entire sphere, its areal radius obeys
 R(r)=r+M+B/r,   R_+=M+2s,   R(r)−R_+=(r−s)²/r.
Calibrate the degree-one separators by the closed form R_+² times
the pulled-back unit-sphere area form: its smooth comass is
(R_+/R(r))², equal to 1 only at r=s. A sphere at precisely that
isotropic radius saturates the limiting bound. The previous bilipschitz
argument gives, for all sufficiently fine h on the fixed annulus,
 inf_Σ Area_h(Σ) = 4π R_+² [1+O(h)],
and for separators within O(h) of that infimum,
 ∫_Σ (r−s)² dA_g ≤ C h.
Set R_h=sqrt(inf Area_h/(4π)); its physically measured enclosed
Q is exact. Thus (R_h²+Q²)/(2R_h)→M including finite Q, and
the limiting area is strictly larger than 4πQ² for |Q|<M.
This is a throat-mass readout in this time-symmetric family, not
a universal inequality on unknown lattice data.

At |Q|=M the same elliptic proof on puncture-excluding domains works
with y²=1+M/r; R(r)=r+M> M has NO minimizing finite-r sphere.
The end is at infinite proper radial distance, since ∫(1+M/r)dr
diverges. A calibrating form M² times pulled-back sphere area still
gives the lower bound. On domain exhaustions shrinking the inner hole,
the true PL least area tends, refining each fixed annulus first, to
4πM²=4πQ²: use a test sphere of arbitrarily small fixed radius after
taking h small. No uniformity up to the singular coordinates is
assumed. More generally U=1+Σ_a M_a/|X−a| with y=sqrt U,
L=±(−∇U) gives 4y³Δy=−|L|² identically wherever ΔU=0, and each
true discrete enclosed charge is ±M_a. The theorem constructs local
constraint solutions and these separate fluxes; it does not assert
that an arbitrary separator of multiple punctures has single-RN area.
Stock 64985bc3 checks the actual RT tetra flux identity, nonlinear RN
source, areal-radius gap, and charged mass normalization. Geometry,
variational existence and area joins are analytic.
