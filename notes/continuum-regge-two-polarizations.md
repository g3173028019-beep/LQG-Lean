[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Both physical transverse gravitons, exactly in the complete 15-edge vacuum Regge operator

On the standard four-dimensional periodic Freudenthal lattice about
Minkowski space, let the longitudinal propagation/momentum direction
be a coordinate axis x, each spatial step a and the time step c a with
0<c<1. The genuine, independently varied length-Regge Hessian has
**exactly two physical, nonzero-momentum propagating axial modes**, one
in the transverse lengths and the other in a distinct transverse
oblique angle. For every resolvable axial momentum their full dispersion
and kinetic/symplectic normalization are equal, with no additional
physical root. A separate flat-background zero row on the longest
body diagonal is retained, distinguished from both the four vertex
translations and the two propagating gravitons. This is not a count
of all polarizations on the earlier *curved* Kasner backgrounds, nor
a statement for general tilted three-momenta or a nonlinear spin sum.
For related standard weak-field studies see
[Hamber & Williams, original lattice TT analysis](https://aeneas.ps.uci.edu/ttmodes_prd.pdf).
The count of continuum massless tensor helicities is not claimed novel.

## Geometric construction of the full matrix, not an inserted continuum stencil

Set a=1 for assembly. Each lattice vertex has 15 forward squared-edge
variations e_M for nonempty subsets M of {t,x,y,z}, labelled by bits
1,2,4,8. Inside each hyperrectangle sum all 24 staircase 4-simplices.
For a simplex of axis order p the vertices are the successively
accumulated axis directions. Let n_i be the barycentric covectors
(-du_0,du_0-du_1,...,du_2-du_3,du_3) in that local ordering.
The inverse background metric is g^{-1}=diag(-c^{-2},1,1,1) permuted
accordingly. Put N_i=g^{-1} n_i, a_i=n_i N_i, k=n_i N_j, and
 D=a_i a_j-k².
The nondegenerate 2-hinge opposite i,j has tangential inverse projector
 P_h=g^{-1}-[N_i,N_j] [[a_j,-k],[-k,a_i]] [N_i,N_j]^T/D.
For local metric perturbations h,l induced by independent edge
variations, the full per-simplex geometric Hessian, up to its common
oriented factor 6V (V=c/24), is the sum over all ten hinges
 tr(P_h l) [h(N_i,N_j)-(k/2)(h(N_i,N_i)/a_i+h(N_j,N_j)/a_j)].
Indeed in positive signature cos(theta_ij)=-k/sqrt(a_i a_j),
delta theta=[delta k-k(delta a_i/a_i+delta a_j/a_j)/2]/sqrt(D),
A_h=12 V sqrt(D) and delta A=(A/2)tr(P_h l). At a flat background
the proper Regge Hessian is minus sum delta A delta theta. The roots
cancel before analytic continuation in the squared time step; dropping
the common factor i of the continued four-volume gives the signed
Lorentzian branch/convention above. Additive angle-branch constants
give zero background deficits and do not change this Hessian.
For 0<c<1 every required proper face and normal Gram is nondegenerate;
the time edge is timelike but time-plus-spatial edges are spacelike.
The resulting real sign is independently consistent with the physical
positive kinetic term below.

In the ordered simplex each local metric h is determined by its ten
edge squares: h_aa=delta s_(a,a+1) and for a<b,
 2h_ab=delta s_(a,b+1)-delta s_(a+1,b+1)-delta s_(a,b)+delta s_(a+1,b).
A forward edge from vertex i to j uses the subset difference and
the actual phase of i. Contract, sum all 24 simplices, and assemble
the two translation characters T in time and X in the axial spatial
direction; transverse momenta are zero. The output M(u,T,X), u=c^-2,
is the complete 15 by 15 reciprocal Laurent matrix, verified
M(T,X)^T=M(T^-1,X^-1).

The finite symbolic certificate does not guess from a few aspect
ratios: every local projector/angle bilinear entry has denominator
dividing D a_i a_j and numerator degree <=7 in u (g^-1, N_i,a_i,k
all degree <=1). The exact monic lcm of all such denominators over
the four possible positions of the timelike axis is
 u²(u-1)²(2u-1)/2, degree 5. Therefore each Laurent coefficient of
the difference from the proposed matrix, after clearing it, has
degree <=12. Thirteen exact integer evaluations of u=2,...,14 certify
all coefficients simultaneously at *every* regular u, including
every strictly subluminal time-to-space ratio. The matrix turns out
affine in u after summation. The companion generator exports these
coefficients straight into stock Lean; no fitted continuum Hessian
is supplied as input.

## What the two original geometry measurements actually see

Define P=u(T+T^-1-2)−(X+X^-1-2). For a genuine unit plus amplitude
choose
 e_M=[1_(y in M)-1_(z in M)](1+T^(1_(t in M))X^(1_(x in M)))/2.
For a unit cross amplitude choose e_12=2, e_13=1+T, e_14=1+X,
with all other edges zero (in particular the decoupled body edge can
be zero). They are not two names for the same linearized solution:
 (e_4-e_8)/2 and (e_12-e_4-e_8)/2
are independent primitive transverse anisotropy and off-diagonal
metric measurements. They are exactly invariant under the four vertex
translations at axial momentum, since the endpoints of each purely
transverse link have equal displacement. On the two displayed
solutions those measurements are (1,0) and (0,1).

The full raw action on the unit plus mode has only rows 4=-P and
8=P nonzero. On the cross mode its only nonzero rows are 4=P, 8=P,
12=-P. Thus P=0 solves all fifteen independent original rows for
both waves. The crossed mode's two time/space three-edge squares
are real geometric link responses; ignoring them and perturbing just
the isolated y+z diagonal does not solve the complete problem.
For either normalized mode e, e(T^-1,X^-1)^T M e(T,X)=-2P; the mixed
bilinear is zero. Reinstating the original Hessian factor c/4,
Taylor's factor 1/2 and physical action 1/(8 pi G) gives the same
positive kinetic coefficient c/(32 pi G) for the two h_+ and h_cross
amplitudes. Their symplectic fluxes are equal and nonzero for genuinely
propagating modes; these are not the zero-body coordinate. The shell is
 sin²(omega Delta t/2)=c² sin²(k Delta x/2).
For fixed physical momentum it converges to the Einstein wave law,
and strict c<1 makes the true axial mode spectrum energy-stable through
the spatial Nyquist edge.

## Exact rank and absence of further axial propagation roots

Each translation column e_M proportional to
 1_(a in M)[T^(1_(t in M)) X^(1_(x in M))-1]
is an exact null direction, independently for each axis a with the
nonzero metric sign/scale absorbed in its amplitude. Row and column
15 vanish identically from the linear Hessian; the length of the long
body diagonal is not a new tensor state. For T,X !=1 gauge-fix
e_t,e_x,e_ty,e_tz and set e_15=0. These conditions remove exactly
the four translations and independent body zero. Reflection/exchange
of y,z separates the remaining raw 10-by-10 operator into an even
7-by-7 block and an odd 3-by-3 block. The explicit basis is in the
reproducer. A six-row proper even minor and a two-row odd minor are
 de=−64 u^5 (T−1)^4 (X−1)^2/(T² X),
 do=−4 u² (T−1)^2/T.
Their full determinants are exactly de*(-P/2) and do*(-2P).
These are exact symbolic Laurent identities, not singular-value
thresholds. Therefore away from P=0 the full matrix has rank 10;
on its nonzero physical shell it has rank 8, leaving precisely the
two independent propagating observables in addition to the five
already identified zeros. On the physical unit circle nonzero spatial
momentum and 0<c<1 ensure T!=1 on shell. The homogeneous and degenerate
time-character cases were not silently included in this minor count.

Files: continuum-regge-two-polarizations.py (independent local
Schlaefli reconstruction, polynomial certificate, exact gauge and
determinant calculation), continuum-regge-two-polarizations-lean.py
(regenerates the same fifteen explicit original rows), and
LQG/Continuum/ReggeTwoPolarizations.lean compiled from source SHA256
d04621dadace4818b725af924bca7cd49ad15433ceb8c715908ad926544c1d03.
Stock Lean verifies **both complete sets of all 15 row identities**
for the recorded matrix at arbitrary rational Laurent variables with
the two inverse relations. Polynomial reconstruction/reciprocal ranks
are independently exact via SymPy; unit-circle interpretation, Schlaefli
geometry and continuum convergence are analytic, not kernel-certified
as full differentiable geometry.
