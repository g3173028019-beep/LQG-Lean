[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Unsmoothed spatial Einstein and lapse-Hessian measurements on the solved black-hole Regge data

The tetrahedral Regge data in continuum-regge-{schwarzschild-throat,
charged-throat,static-lapse-smarr,charged-puncture-static-class}.md solve
the full set of *conformal* vertex constraints. Previously the static
spatial tensor was only read after smoothing the metric first. That
qualification is unnecessary for the following new measurements. Use
the original dihedral angles on every edge and the true unfolded
normal-derivative jumps of the physical PL lapse across every face.
Both give locally strong L² convergence at rate O(h) **after assigning
each actual intensity to its cell**, as well as weak convergence of
the original singular geometric measures. This includes the Ricci,
lapse-Hessian and Maxwell stress in every component of the selected
initial-time Einstein–Maxwell staticity test. It is not pointwise
convergence of the unsmeared line/face measures, nor is it stationarity
in all unconstrained spacetime edges.

## Actual seven edge stars and their Einstein tensor

In the fixed Freudenthal chart write g=exp(2f)δ, f=2 log y.
An edge x→x+hr has r equal to a nonempty binary triple (seven choices);
x_e is its midpoint, l_e=h|r| exp[(f_i+f_j)/2], ε_e its true deficit.
For *smooth sampled* f each edge star is a smooth scale-independent
function of nodal differences. Its central inversion about x_e reverses
all chain tetrahedra, so the Taylor expansion in h is even. Constant
and linear terms vanish. At order h² it is linear in D²f plus a
quadratic polynomial in ∇f. The family f=−2log|x−c|+constant makes
the actual deficit vanish identically: by the Euclidean chord formula
all tetrahedra embed by linearly interpolating the inverted vertices
(the local PL inverse argument is given in the Schwarzschild note).
These functions have every possible nonzero first derivative v and
D²f=v⊗v−|v|² I/2 at the evaluation point. Consequently the entire
order-h² coefficient is its flat linear Hessian coefficient on
 P=D²f−df⊗df+|df|² I/2.
There is no independently assumed continuum Regge identification here.

Compute that flat derivative on the six basis quadratics about the
edge midpoint. For each r enumerate the six cube-chain permutations;
for every edge i→j of the chain with direction r the translation to
the marked edge is unique. Differentiate its interior angle using
the actual six-edge Gram variation established by the earlier stock
orthoscheme leaf. Stock 2628ac24 verifies all 24 marked-vertex angle
entries, all 42 combined coefficients and the six-component tensor
assembly. Uniformly on compacta with bounded C⁴ data,
 |r| ε_e/h² = C_r(P(x_e))+O(h²),
 C_x=−P_xy−P_xz−P_yy−P_zz,
 C_y=−P_xx−P_xy−P_yz−P_zz,
 C_z=−P_xx−P_xz−P_yy−P_yz,
 C_xy=2P_xy, C_xz=2P_xz, C_yz=2P_yz, C_xyz=0.
All seven vary geometrically. Zero *leading* body-diagonal coefficient
does not set that actual deficit to zero. Assembly is
 Σ_r C_r(P) rrᵀ/|r|² = P−tr(P)I = −G_ij(exp(2f)δ)
in Cartesian covariant components. For example the conformal metric's
Einstein tensor is −f_ij+f_i f_j+δ_ij Δf. Different midpoint choices
within a common cell cost O(h) on smooth data.

Crucially the solved metric is not the sampled metric. For
e_i=y_i^h−y(x_i), previous variational estimates give ||e||₂ and
||D_he||₂ = O(h²), in the h³-weighted nodal norms. Hence each finite
translation difference e_(i+s)−e_i is O(h³) in that L² norm. For
δf_i=2log(y_i^h/y(x_i)), write δf_i=b_i e_i by the mean-value
integral on a fixed positive interval. Since neighbor variations of y
and of y_h are pointwise O(h), b_(i+s)−b_i=O(h). Therefore the same
L² difference bound holds for δf. On the compact shape-regular portion,
every actual edge-star deficit is uniformly Lipschitz in these
relative f's. Each of its seven intensities changes by only O(h³)
in weighted L² when going to the solved geometry. It follows directly
that || |r| ε^h/h² − C_r(P) ||_(L² local cells)=O(h).
An inverse pointwise bound alone would not prove this statement.

There is also an intrinsic action interpretation. Perturb each actual
squared edge length by h² rᵀ S(x_e) r, for a smooth compactly supported
covariant metric test S, with no source on the outer boundary. Schläfli
gives the *exact* derivative of E=Σl_e ε_e as Σ ε_e δl_e.
Thus on the genuinely solved discrete data
 δE → −(1/2)∫ exp(−f) G_ij S_ij dx
     = −(1/2)∫ sqrt(|g|) G^ij S_ij dx,
with O(h) error for each fixed smooth test (our E is one half of the
usual integrated scalar curvature). Replacing the midpoint contraction
by the test integrated along the actual edge with its affine parameter
has the same limit. The corrected actual *edge* Einstein measure is not
a smooth curvature density in total variation at finite h. One may
recover covariant Ricci via Ric=G−g tr_g G in three spatial dimensions,
using actual local metric factors with uniform O(h) geometric error.

## Native Hessian: no chart finite-difference Hessian and no smoothing

Let N_h be the independently obtained lapse on the solved geometry,
interpolated affinely on each actual tetrahedron. At an interior face
F choose a chart orientation from tet − to +. In the common intrinsic
unfolding the two tangential derivatives coincide, so the Hessian of
this PL scalar is supported on F with weight
 j_F n♭⊗n♭ dA,  j_F=∂_(n+)N_(+)−∂_(n−)N_(−),
where both unit normals point from − to +. Reversing the orientation
does not alter this tensor. More precisely this is the intrinsic
face-jump Hessian measure on the flat simplices and their unfolded
open faces; the codimension-two skeleton carries no independent weak
first derivative of bounded PL gradient. Use the pullback of either
incident normal covector when comparing to the common chart; they
differ by O(h) there. Its normalized cell version divides the face
mass by h³; its covariant *density* converges to sqrt(|g|) Hess_g N.

Proof for smooth samples: a flat affine lapse has zero jump. Each
shape and its inverse-normal factors are smooth in finitely many nodal
conformal differences. Removing the common scale exp(f), Taylor
expansion around the physical face in a specified orientation gives
 exp(f) j_F/h = L_F(D²N)+M_F(∇f,∇N)+O(h).
The first piece is precisely the flat jump for a quadratic test on
that pair; the second is bilinear. There are no other terms at this
order: gradients depend linearly on the lapse differences, constants
drop out, and a uniform metric scaling only removes one normal factor.
Calibrate the mixed term by the same *exact* inverted vertex embedding:
take N=p·Φ(x)+constant, affine in the Euclidean image coordinates.
Its true PL normal jump vanishes. Its arbitrary gradient w at the
point and arbitrary gradient v of f can be varied independently, and
D²N_ij=Γ^k_ij(f) w_k by affine-coordinate flatness of Φ. Hence each
face type measures L_F(H), H=D²N−Γ(f)·∇N, not the flat Hessian of the
coordinate samples.

For clarity, if n is the unnormalized flat integer face normal, the
flat reference face area is h²|n|/2. If Δg2 is the difference of
the exact chain-tetra gradients of the twice-quadratic q2=xᵀP x at
h=1, then L_F(P)=Δg2·n/(2|n|). The leading physical covector normal
is exp(f) n/|n|; physical area is exp(2f) times flat area. Accordingly
the leading aggregate face mass per h³ is exp(3f) H: stock 3ad3ab6c
evaluates the actual 12 distinct triangles per cell (exterior lower
triangles include the translated neighbor, interior ones swap adjacent
chain order) for every one of the 36 matrix coefficients. Independent
check: for an exact quadratic q the flat interpolation error I_h q−q
is h-periodic, since q shifts by an affine function. Its mean
distributional Hessian over a cell is zero, giving the same full tensor
identity, including the appropriate sides at cell boundaries.

For the fixed-flux shear lapse families the previous holomorphic
response estimate gives ||w_h−w_sample||_(H¹,h)=O(h²) for w=yN,
in addition to this bound for y. On a region where y has a positive
lower bound and y_h uniformly bounded lattice gradient, the ratio
N_h=w_h/y_h satisfies ||N_h−N_sample||_(H¹,h)=O(h²) by the discrete
product rule. In the neutral case any admissible harmonic numerator
w likewise comes from the harmonic family y+τw with zero electric
field and the same estimates on a compact domain. Thus the L² norm
of each original tetrahedral covector-gradient error is O(h²).
The normalized normals in the jump formula also change by O(h²) in
cell L² (smooth functions of local vertex factors), while the sampled
lapse gradients are uniformly bounded. Consequently the jump changes
by O(h²) in cell L², and the scaled jump j_F/h by O(h). The actual
area and normal projectors remain O(h) uniformly close to their
smooth face values. This proves the claimed strong O(h) estimate for
the complete 12-face tensor assembled within each cell. As for edges,
there is no assertion that the original surface-supported distribution
is itself an L² function.

## Full Schwarzschild/RN/MP and nonstatic binary discrimination

Take the actual vertex lapse, native edge Ricci, native face Hessian
and the actual divergence-free face-flux tetrahedral Maxwell field.
The last is O(h) accurate in the uniform local norm for smooth fixed
data. Multiplication by the actual local lapse and metric factors is
stable in the preceding estimates. Consequently
 B=N(Ric+2 E♭⊗E♭−g|E|²)−Hess_g N
is recovered in every component by these native measurements (cell L²
O(h), original measures distributionally). It tends to zero for the
single RN/Schwarzschild or same-sign extremal MP solutions, but not
for a generic nonextremal binary that satisfies all the same scalar
constraint and maximal lapse equations. At the common-ratio two-hole
midpoint, the orthonormal zz-minus-xx limit remains 384ab/(D⁴Y³)
as in the static-tensor note, *from the original hinge/face data*.

For a shrinking smooth average of physical radius comparable to ρ,
the rescaled test's L² norm is O(ρ^(−3/2)), hence the cell average
error is O(h ρ^(−3/2)) plus O(ρ) variation of the smooth tensor.
Moving a native line/face mass to its assigned cell introduces
O(h/ρ+h²/ρ^(5/2)) additionally: Lipschitz norm of the normalized
test is O(ρ^(−4)), moves cost O(h), and the sum of absolute masses
on intersecting cells is O(ρ³+hρ^(3/2)) by the preceding finite-type
L² error and bounded target (h≤ρ). Both errors vanish if
ρ→0 and h=o(ρ^(3/2)) at fixed physical parameters. The geometry is
not mollified and then differentiated. This establishes an actual
spatial Regge continuum correspondence on these selected curved
solutions, but not a four-dimensional Regge evolution or a vacuum
spin-foam continuum measure. The kernel checks the exact simplex
tables and their tensor assembly. Möbius calibration, nonlinear
solution bounds and norm/measure limit are analytic, not kernel proofs.
