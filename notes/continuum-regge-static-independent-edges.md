[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The genuine independent-edge static Regge variation, its seventh mode, and the charged-body correction

The preceding raw-hinge note reconstructed the GR static spatial tensor
from the original edges and triangles on conformally solved puncture
initial data. Here vary the actual action in **every squared length**,
not just in conformal factors. Two distinctions result. First, on neutral
Schwarzschild, *all seven* independent normalized spatial Euler rows go
to zero strongly. Second, on a generic charged RN/MP slice, the original
conformal interpolant need not pass that same test even though its smooth
tensor limit is static: a genuine extra lattice mode feels the Maxwell
shear. On compacta away from lapse zero, it can be removed *exactly one
cube at a time*, with an explicit leading squared-length correction.
No spacetime evolution or exact solution of all simultaneous finite
static Einstein–Maxwell equations is asserted.

## Exact edge derivative of the lapse-weighted curvature

Fix the native PL nodal lapse N and the reference face fluxes. Write
s_e=l_e² and define D_N s_e=(N_i+N_j)s_e for the endpoints i,j.
Because E=Σ ε_e l_e obeys Schläfli, D_N E=E_N=Σ ε_e ∫_e N ds,
where this line integral is l_e (N_i+N_j)/2. Include the standard
boundary angle; below, arbitrary metric probes have compact support
away from the boundary. In a tetrahedron any independent δs is a
unique constant symmetric chart metric variation S_t, with the common
tangential restriction across each face. For each actual edge set
T_e=S_t(t,t) for the physical unit tangent; this is well-defined.
For each face F its intrinsic trace tr_F S is also unambiguous.
With the oriented lapse-normal jump j_F in the raw-hinge note, exactly
 2 δE_N = Σ_e ε_e l_e Nbar_e T_e − Σ_F ∫_F j_F tr_F S dA.             (1)
This holds even for rapidly alternating edge variations, at curved
piecewise-flat geometry, not just for samples of smooth tensors.

Proof: for each oriented simplex and incident face pair meeting at e,
write outward normals n,m, n·m=−cosβ, with outward conormal in face n
equal to (m+cosβ n)/sinβ. Differentiation of that Gram angle gives
 −2 δβ=S(n,m_out-in-face-n)+S(m,n_out-in-face-m).
Consequently the −Σ e∫N δβ term turns, by the 2D divergence theorem
on each triangle, into half the sum over its incident tetrahedra of
∫_F S(n_out,grad_F N). In each flat tetrahedron the vector
(S♯−tr(S)I)grad N is constant, hence has zero net boundary flux;
summing its decomposition gives half the sum of ∫ tr_F S ∂_out N.
Across the two sides the outward derivatives sum to −j_F. The original
Σ Nbar ε δl term gives the first term in (1). This also independently
identifies the face measure as Hess(N)−g ΔN in the actual variational
law, with no separate finite-difference Hessian.

## The matter functional appropriate to the previously solved constraints

Let J=Σ_t |t|₀ L_tᵀ g_t L_t / sqrt(det g_t), each constant RT flux
density L_t fixed. The canonical extension of the earlier
conformal variational Hamiltonian to arbitrary shapes is
  H_N = D_N(E+J) = E_N + D_N J.
On the conformal submanifold this is exactly (1/2)Σ N_i y_i F_i,
with F_i=∂_(y_i)(E+J). Its interior lapse rows therefore vanish
identically on the known solutions, as do its conformal metric rows
for the independently obtained Jacobi lapse (with the specified
Dirichlet data). This clarifies the minus sign in continuum gravity:
D_N J is −NJ for *constant* N, not +NJ.

For general PL lapse let J_N=Σ Nbar_t J_t (actual cell integral of N;
Nbar_t its four-vertex average). In each simplex define A_N(g) by the
metric Gram variation with edge squares (N_i+N_j)s_e. This is linear
in g. By homogeneity DJ_t[2 Nbar_t g]=−Nbar_t J_t. Accordingly
D_N J_t+Nbar_t J_t=DJ_t[A_N(g)−2Nbar_t g]. If the lapse has bounded
lattice gradient, the bracket is O(h) times |g|, and its variation
is O(h) times |S_t|. The first and second derivatives of bona fide
J_t are O(h³) on a common positive regular metric set, for bounded
physical fields. Hence
 |δ(D_N J_t+Nbar_t J_t)| ≤ C h⁴ |S_t|.
For J_N itself the exact variation at fixed real flux is
 δJ_N=∑ ∫ N (E^i E^j−g^ij |E|²/2) S_ij dvol.
This uses the conservation of the face flux, not a fixed coordinate
covector in the metric variation.

For a smooth test S, (1) and the raw-hinge theorem now prove that
the derivative of this *same* H_N converges (O(h)) to
 −(1/2)∫ sqrt(g) [N(G+2 E♭⊗E♭−g|E|²) +g ΔN−Hess N]^ij S_ij dx.
The independent continuum constraint R=2|E|² and trace-lapse
equation ΔN=N|E|² reduce this bracket to the target static residual
B of the previous notes. This conclusion is convergence of actual
field-equation tests, not simply a posteriori curvature matching.

## Seven independent squared-edge equations; six continuum probes

At a cell anchor x define the seven coefficient fields
 A_r(x)=(2/h³)∂H_N/∂q_(x,r),   δs_(x,r)=h² δq_(x,r),
r∈{x,y,z,xy,xz,yz,xyz}, all other independent lengths fixed. Interior
stars span only boundedly many cells. Formula (1) expresses each A_r
in terms of finitely many normalized oriented ε/h², face jumps j/h,
shape normals, areas, and the physical matter stress, with bounded
smooth coefficients of local simplex geometry. The previous raw-hinge
estimates show every A_r has a *smooth* limiting a_r with O(h) local
cell L² error. Moving contributions across one of these finitely many
translations costs O(h) on the limiting smooth fields. Testing each of
the six smooth symmetric matrix entries separately in the preceding
weak limit identifies
   Σ_r a_r rrᵀ = −exp(−f) B   (Cartesian covariant components).
Here we used δq_r=rᵀ S r. There is a genuine null direction of this
six-by-seven map:
   v=(1,1,1,−1,−1,−1,1).
Indeed rrᵀ for the body is the sum of the three face tensors minus the
three axial tensors; the first six span all symmetric matrices. Thus
at a static solution all a_r=k v_r, and the seventh must be computed,
not discarded on the strength of continuum tests.

For the body edge in a unit flat chain ordered (a,b,c), a unit
squared-edge probe while holding the other five fixed has
 S_ac=S_ca=1/2 and every other component zero. This *same chart*
variation solves the six Gram equations at an arbitrary shape,
since those equations are linear in squared lengths. At smooth
conformal scale it has zero area trace on every actual flat-limit
triangle (axis normals or differences of adjacent chain axes).
The curvature part of its row vanishes to leading order regardless
of N: its edge deficit ε_body/h² tends to zero; tr_F S is O(h); and
j_F/h stays bounded in cell L². The physical Maxwell covector need
not vanish. At a point with g=e^(2f)δ, fixed-flux matter contraction
in each chain reads exp(−f) E_a E_c, where E_i are covariant chart
components. The six permutations then give the actual normalized row
   k=a_body = −(2/3) N exp(−f) (E_x E_y+E_x E_z+E_y E_z).            (2)
Stock 0cfca866 checks the true six-edge metric perturbation, all four
triangle area traces, the six tetrahedral stress contractions, and
the actual geometric stiffness below from all incident dihedral
angles. A coordinate-axis field can have k=0, but a radial RN field
away from the coordinate planes generally does not. On a ball about
x=y=z>0 in a nonzero exterior RN field, k is strictly negative if
N>0. This is an obstruction to treating the purely conformal
charged mesh as satisfying all seven individual Euler rows, **not**
an obstruction to RN itself or to other Regge approximants. Neutral
Schwarzschild has k=0 and B=0, proving A_r=O(h) in L² for every
independent edge orientation even on the original solved geometry.

## Exact local elimination on a static exterior and its size

A body diagonal belongs to exactly one cube. The only faces incident
to it are internal to that cube. Its S changes no metric intrinsic
to a cube-boundary triangle, so tr_F S there is identically zero
even before passing to the flat limit. Formula (1) and the local
Maxwell terms show ∂_(qbody) H_N depends only on the lengths and
data in that one cube, not on any other body's value. It is therefore
legitimate to solve all body equations independently, rather than
assuming that eliminating one of them will spoil another.

At the flat unit cube the six dihedral derivatives at the body
itself each satisfy |r| β'=1/2, so ε'_body=−sqrt(3) for a unit
normalized square displacement; its bare action Hessian is −h/2.
More generally at the smooth conformal data the diagonal Hessian is
   (2/h) ∂²_(qbody) H_N = −N exp(−3f)+O(h)
uniformly on each fixed compact exterior with |N| bounded below.
Here bounded nodal lapse gradients control variations of normals in
the face part by O(h) after this normalization: areas are O(h²),
D_q j is bounded, and j itself is bounded; the electric part is
O(h³) before normalization. True tetra shapes are uniformly O(h)
from the local conformal flat scale, and ε=o(h) uniformly from
relative nodal consistency (O(h^(3/2)) suffices). These estimates
persist with O(h+|δq|) error while the body input moves slightly.
The formula can be used on an interior region of a fixed-sign lapse;
it is *not* an elimination theorem at a horizon N=0.

Initially (2) implies ∂_q H_N/h=(h²/2)A_body is O(h²) in cell L² and
O(h^(3/2)) uniformly. The latter uses the solved pointwise conformal
error and shape-independent cancellation of the first Taylor
derivative of smooth deficits; the face terms are smaller since
tr_F S=O(h) and j bounded. By the scalar mean-value theorem and
the preceding uniformly separated Hessian, every cube has a unique
nearby root q* for its true body force (and all cells can be updated
simultaneously). The normalized increment obeys
 ||δq||∞=O(h^(3/2)),   δq/h²=b+O_(L²)(h),
 b=−(2/3) exp(2f) (E_x E_y+E_x E_z+E_y E_z).
Thus the actual squared body-edge length changes by h⁴ b to leading
order in the cell-L² sense, not by a macroscopic shape deformation.
The correction above can be computed from the original finite
action; it is not obtained by defining the answer to be continuum RN.

For completeness the effect on every other row can be tracked.
At the unit flat star, a *constant* unit normalized body perturbation
has (2/h)∂²_(q_r,q_body summed)E=−v_r on all seven actual edges: the
full dihedral enumeration is in the stock leaf. The six local
|edge| δβ for a base tetra's 01,02,03,12,13,23 edges are respectively
0,−1/2,1/2,1/2,−1/2,0. Under smooth conformal scale the leading
factor becomes N exp(−3f). Since δq/h²=b+O(h) in cell L², every
neighbor translate also tends to this same smooth b at O(h). Local
shape coefficients differ from their conformal values by O(h),
and the quadratic Taylor remainder after rescaling is bounded by
C||δq||∞ ||δq||₂/h²=o(h). Lapse-face/matter changes make O(h)
or smaller contributions after normalization (bounded gradients,
shape regularity). Thus the actual corrected rows have limiting
coefficients a_r−N exp(−3f) b v_r. On the static exterior this is
zero for *all seven*; the body row is exactly zero at finite mesh.
For cubes near the edge of an update region the assertion is local
on smaller compact subsets whose star is entirely updated.

The corrected metric no longer belongs exactly to the original
conformal ansatz: no claim is made that all its original nodal
constraint or conformal lapse equations still vanish exactly. The
initial conformal metric satisfied those rows exactly but could miss
the charged seventh shape mode; after local shape elimination all
independent static metric rows are consistent, with one row exactly
solved. A global exact and stable solution of all independent finite
static/spacetime equations remains open. Geometry and analytic
estimates above are not end-to-end Lean proofs.
