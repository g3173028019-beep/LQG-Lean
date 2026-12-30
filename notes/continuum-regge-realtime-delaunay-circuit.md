[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Arbitrary spatial 2↔3 cavities: the actual gravitational frequency is two divided by the signed in-sphere power
The five co-spherical points in the preceding symmetric example were not
a coincidence. For *any* nondegenerate convex Euclidean spatial five-point
bipyramid with an internal marked diagonal piercing its equatorial
triangle, the true continuous-physical-time gravitational length mode has
frequency squared 2/Psi. Psi is the signed power of the spatial circuit
under a circumsphere test. The result comes from the edge equations of all
twelve original Lorentzian four-simplices per time step. It is a selected
spatial star, not a claim that every mode of a global Delaunay mesh is stable.

## Quantities measured just on the flat initial geometry
Choose Euclidean coordinates A=(0,0), B=(l,0) along the first axis,
and C_i=(z_i,y_i), y_i in the oriented 2D plane normal to AB, cyclically
ordered so all D_i=det(y_j,y_k)>0 for (i,j,k) cyclic. Put S=sum D_i,
D=D_1 D_2 D_3, mu_i=D_i/S. The ring weighted mean has zero transverse
coordinate and axial coordinate zbar=sum mu_i z_i; 0<zbar<l. The unique
positive Radon relation reads
 lambda_A A+lambda_B B=sum mu_i C_i,
 lambda_B=zbar/l, lambda_A=1-lambda_B.
The invariant squared-length quantity and the unique nonaffine lapse are
 Psi=sum mu_i |C_i|²-lambda_A|A|²-lambda_B|B|²,
 rho=lambda_A eta_A+lambda_B eta_B-sum mu_i eta_i .
Here 1+eta_i(t) is the actual positive wall lapse at each vertex. Psi
is unchanged by translating or rotating the entire flat cavity. In
particular with the chosen origin put B_i=|C_i|²-l z_i; Psi=sum mu_i B_i.
Any sphere through A,B has axial centre l/2. The weighted sum of its
five vertex powers is exactly Psi. For the sphere through A,B and the
other two equators, the power of the missing C_i is Psi/mu_i. The
central-edge spatial triangulation is thus strictly Delaunay iff Psi>0.

## All four affine wall-lapse components are exactly flat, even nonlinearly
Any lapse with rho=0 is the restriction of a unique affine function
N(X)=c+g·X to the five distinct vertices. For an individual true time
step d let Q be the positive square root of I+(d²/4)ggᵀ. The lower
and upper points have literal Minkowski positions
 (t_i^±,x_i^±)=(±d N(X_i)/2, Q X_i).
Their squared distances on the same cap are |X_i-X_j|²; the vertical
and forward slant squares are -d²N_i² and |X_i-X_j|²-d²N_iN_j,
respectively. Each cap is a single flat spacelike hyperplane with
unchanged original dimension-three metric. The tetrahedral prisms tile
the true flat slab and their corresponding staircases triangulate it.
Successive steps with *different* affine functions are glued by the
time-oriented Minkowski isometry matching the shared whole spacelike
hyperplane. No curvature concentration or artificial matter is introduced
at the gluing. This holds for either spatial subdivision, any positive
affine lapse within the non-null chamber, finite amplitude and time
dependence, not just the first four directions of a kernel in a Jacobian.
It also identifies time/acceleration prescriptions that must NOT be counted
as gravity response. With other drives only the circuit combination
rho can enter the first force about flat data.

## Direct generic Lorentzian temporal stiffness
Keep the axis endpoints first in the staircase order used in the former
note. The local squared edges are the lower/upper horizontal axis and its
cross-time diagonal b; P,Q are the raw mixed derivatives with b, G the
diagonal derivative. In one spatial tetrahedron (A,B,C_i,C_j) write
C_ij=y_i·y_j, t_ij=det(y_i,y_j)>0, r_i²=|y_i|². The raw horizontal
log-area-squared derivative of ABC_i is alpha_i=B_i/(l²r_i²), from
the signed Heron formula with all external lengths held fixed. The
direct leading angular dyads from its four time staircase simplices
give, for the Euclidean fourth coordinate BEFORE rotating it to physical
time,
 lim d(P+Q)_ij =
  l [alpha_i(r_i²-C_ij)+alpha_j(r_j²-C_ij)]/(8 t_ij),
 lim dQ_ij =
  [alpha_i(r_i² z_j-C_ij z_i)+alpha_j(r_j² z_i-C_ij z_j)]/(8 t_ij).
The leading G is minus their sum of mixed entries, with zero direct
horizontal-horizontal coupling. The local certificate
continuum-regge-realtime-circuit.py derives these expressions from all
four original Gram dyads with arbitrary apex coordinate and independent
unequal equatorial heights. Only one divergent/one finite barycentric
normal survives: with two finite the scaled dyad vanishes, and with
both divergent its leading normal-normal terms cancel because the
repeated vertical squared length is prescribed. Signed Lorentzian
time reverses the two displayed Euclidean 1/d coefficients (divide the
analytic Euclidean action at i d by i); at a flat initial background
there is no deficit-area Hessian. This sign was independently checked
with the unreduced real Lorentzian Gram at finite d in the symmetric
note. No continuum Fierz-Pauli scalar proxy is used.

Use D_i y_i+D_j y_j+D_k y_k=0 to sum the two wedges at y_i. Thus
 sum_{j adjacent}(r_i²-C_ij)/|t_ij|=r_i² S D_i/D,
 sum_{j adjacent}(r_i² z_j-C_ij z_i)/|t_ij|=r_i² S D_i zbar/D .
Consequently on the genuine full star
 dP -> -lambda_A M, dQ -> -lambda_B M, dG -> M,
 M=S² Psi/(8 l D).
For Psi nonzero eliminate the actual slanted equation. Both endpoint
coordinate changes from square to proper length supply factors 2l.
The physical proper-length kinetic coefficient is
 K=lim 4l² d P Q/G=l lambda_A lambda_B S² Psi/(2D).
It is nonzero at arbitrary strictly Delaunay OR strictly non-Delaunay
configurations and has the corresponding sign. At Psi=0 this leading
time-continuum Legendre construction is singular; the preceding
symmetric example proves an exact finite-step row loss, not asserted
here on every generic star.

## Independent static force and the complete physical wall drive
At fixed external spatial rods vary the central length l: z_i'=1-z_i/l,
r_i r_i'=-z_i z_i'. Let phi_ij be the spatial angle around AB in the
corresponding tetrahedron. The fixed inter-equator squared distances
give C_ij'=-(z_i'z_j+z_i z_j'), whence
 phi_ij'=[z_i'(z_j-C_ij z_i/r_i²)+z_j'(z_i-C_ij z_j/r_j²)]/t_ij .
Summing with the previous two-wedge altitude identity and differentiating
delta=2pi-sum phi_ij gives
 F_l=delta'=-l lambda_A lambda_B S²/D<0 .
For example this is the usual spatial expression
 -l² V_A V_B/(6 V_1 V_2 V_3), with V_j the tetrahedral volume omitting
vertex j. For comparison with spatial Pachner Hessian identities see
[Dittrich and Steinhaus](https://arxiv.org/abs/1110.6866v2); it is the
separate *temporal* stiffness that determines propagation here.

To fix the force in the only remaining lapse channel, use caps eta=0,
ring eta=-1, so rho=1 at differential order. On each flat tetrahedron
the interpolated lapse gradient is then purely transverse; its outward
normal jump along the radial face ABC_i is
 sum_j (r_i²-C_ij)/(r_i |t_ij|)=r_i S D_i/D.
The independently varied proper spatial triangle has derivative
partial_l(l r_i/2)=B_i/(2r_i). Their product summed over i is the
horizontal Regge force from the actual cap expansions,
 A_c=S² Psi/(2D).
The timelike vertical contribution from the varied AB has zero lapse
variation at flat deficit. Equivalently differentiate the true weighted
static action sum [(N_i+N_j)/2]|e|delta_e. The static endpoint momenta
are O(d) on equal-length tilted prisms for all nearby lapse data:
horizontal end turns are O(d); even unequal vertical timelike lengths
give scaled-area derivatives O(d) since the two long squares only
differ by O(d²). Thus the reduced temporal density S_{0,v} vanishes at
v=0 for all static lapses; there is no hidden first-order eta-dot force.
The finite nonsingular scaled-Gram and implicit Cauchy proof extends to
these arbitrary fixed nondegenerate star shapes.

Finally the true linearized proper-distance readout x obeys
 K x''=F_l x+A_c rho(t), or
 x''+(2/Psi)x = rho(t)/(l lambda_A lambda_B).
In particular the causal exchange pole, after eliminating the original
internal edge from one triangulation, is not removable by redefining
local wall variables. The physical variational wall traction conjugate
to rho changes by A_c x at linear order, apart from local wall-data
terms (and those pure pp terms vanish in the leading weighted static
action). On history/observation time intervals separated by a gap,
its Delaunay retarded kernel is
 [A_c²/(K omega)] sin(omega(t-s)),  omega²=2/Psi.
For Psi<0 use the corresponding hyperbolic sine. The alternate two-
tetrahedron subdivision has no interior variables or such cross-history
response. Post-drive wall traction distinguishes the two regulators
without entering the cavity; a local boundary counterterm on measured
wall data has zero mixed derivative on separated supports, so cannot
restore this part. The kernel has temporal rank exactly two on any
open earlier and later windows, from the independent sine/cosine
columns (or two real exponentials); two source pulses at distinct times using the same nonaffine
spatial profile can set its two phases. One extra real canonical pair,
or a true history dependence, is necessary to encode this linear
response in the coarse wall description. This is not the separate
4D nonlocal determinant problem of [Dittrich, Kaminski and Steinhaus](https://arxiv.org/abs/1404.5288v2).

Status: generic symbolic raw simplex and three-wedge identities
continuum-regge-realtime-circuit.py 33e5624b...; finite exact flat
embeddings, geometry, continuum Cauchy and rank arguments analytical.
The earlier finite-step symmetric matrix remains independently kernel-
supported in the algebra indicated in its note. No global fixed-box
Einstein evolution, graph-changing EPRL measure, or essential
self-adjointness conclusion is inferred from one edge.
