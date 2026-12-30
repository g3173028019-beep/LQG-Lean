[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Stronger true positive spectral-end lower J^-68 by eight physical complement-paired paths

This improves the preceding six-square separated-h lower in separated-complement-square-spectral-lower.md, using the SAME actual separated growing-h curved intrinsic area box, usual fixed finite real gamma, full ordinary radial and side sums and the same physical integrated triangle/theta estimates. In particular no new toy triangulation, no matched-neighbor h equality, no group/spin cutoff. The improvement is both in the power and in the sign: for a single genuine normalized cap diagonal state,
    c_gamma J^-68 <= lambda_+(T_h) <= rho_h=||T_h|| <= C J^-1/288 polylog(J),
where lambda_+ is a genuinely positive eigenvalue at the positive spectral end (the full spectral radius could still be occupied by a negative branch). The previous six-square offdiagonal lower was J^-108; a simpler six-square diagonal choice with both caps' D1 zero gives J^-78. The stronger bound below uses an explicit optimal-sized sparse path packing on this actual link. The relative normalization/propagation question is STILL open; J^-68 is far too weak to compare the absolute coherent-window J^-13 upper to the full norm.

## 1. A genuine complement-invariant cover of the physical 24 dual cells

Each cell is labeled by the actual rank-one/rank-two/rank-three link chain t=(x,y,z). Its neighbor is another chain with exactly two shared link vertices, and its real shared side tetrahedron corresponds to that shared primal edge. The following four representatives, shown as (center,leaf,leaf), and their bit-complement images cover every physical chain exactly once:
    ((1,9,11), (8,9,11), (1,9,13));
    ((2,3,7), (2,6,7), (1,3,7));
    ((2,3,11), (2,10,11), (1,3,11));
    ((1,5,7), (1,5,13), (4,5,7)).
Activate only the two actual shared edges between each center and its leaves. This gives eight disjoint three-cell paths in the actual side dual graph. There are exactly sixteen active primal edges and the remaining twenty form a CONNECTED graph of all fourteen primal link vertices. The complement sends a path to its distinct partner and preserves the active edge set. Both assertions are exact finite checks, not a drawing or a combinatorial approximation.

On BOTH caps m=n choose each active edge its leaf's actual equatorial spin h_leaf. All inactive slice colors are zero. Every leaf tetra is then a normalized bivalent cup in its h/active slice color. Every center tetra is the normalized trivalent invariant of h_center and its two leaf spins. The center triangles are strict for the actual area ratios: the integer-scaled squared Heron triples at the tilted reference are
    (45084000,7269600,52962000),
    (15147600,15147600,40357200),
    (19874400,19874400,45084000),
    (40357200,52962000,7269600),
respectively, repeated by complement. Positivity and the strict ordinary triangle inequalities on their square roots are exact (a check uses c<=a+b or (c-a-b)^2<4ab for each squared length c, and all a,b>0). Shrink the SAME true local area-coordinate box if necessary; these strict triangle margins persist and scale linearly with J. Adjacent area equalities at the reference can be avoided by an arbitrarily small perturbation within the verified 12-dimensional area box, as before. Therefore we may keep all adjacent h separated by c_sep J and all complement h exactly equal by geometric rounding. Choosing integer spins gives every parity. These cap states are legitimate nonmacro basis vectors in the full h Hilbert space, not required to coincide with the semiclassical geometry used to choose the equator.

## 2. The entire uncut spin sum is nonnegative on this actual diagonal

Every inactive side tetra has both outer slice labels zero, so its two true longitudinal spins coincide, with the unique normalized bivalent cup. The inactive primal graph is connected: it forces ALL fourteen radial colors to be the same common j. No cutoff on that j has been inserted. At fixed j, only the sixteen active side tag spaces are nontrivial. Their actual identity contractions occur just inside the eight independent path components. Each component yields a scalar F_p(j), the product/integral of its three genuine four-cell vertices with its two active side identity sums and every outside normalized bivalent cup, in a fixed spin-real phase convention.

For the global orientation, canonically order each cell's roles A,B,C,D,E as in separated-complement-square-spectral-lower.md. All cap h and slice m=n labels are integer, hence every wedge reversal sign in these faces is one. Around each rank of true radial faces the two types of side roles alternate, so the number of reversed magnetic wedges relative to actual cyclic orientation is exactly half its degree. Across the entire link the total is 36, even. Every radial color is the same j: the global sign is epsilon_j^36=1. Every side identity is contracted in its actual normalized basis.

Under bit complement, D and E are exchanged, C fixed, so canonical magnetic ordering reverses D--E in each cell, whose label is now j. A component has three cells, contributing epsilon_j^3. On the normalized inactive side cups the radial slot order reversed by complement costs epsilon_j per inactive incidence (ordered by rank), never an assumption that an antisymmetric cup is itself invariant. Each path of three cells has nine side incidences and four active incidences, hence FIVE inactive ones; their sign is epsilon_j^5. Taken together epsilon_j^(3+5)=1 for each component reflection. Active side tag slot permutations occur on both ends of EACH contracted identity inside that component, and their orthogonal basis changes cancel. At the exterior caps choose the unique tags on each complement image by the same physical unitary permutation; take these same tensors on both caps. Therefore the reflected path scalar equals the original in the real basis (or its conjugate in another basis). No relative j-dependent phase remains.

Consequently the actual normalized cap diagonal is exactly
    <m,T_h m> = w(m) sum_(j>=0) d_j^14
                    product_(p in four representatives) |F_p(j)|^2 .
Every j is summed, every permitted active side tag is included, all group variables are integrated. This is a positive square structure particular to these real reflected cap labels. The existing full uncut transfer convergence ensures the sum in its physical order. It does not imply general positivity of the full operator in other states.

## 3. The genuine j=0 lower and positive spectral eigenvalue

At j=0 every active side with legs (m,m,0,0) has the unique normalized bivalent cup. At each leaf the active graph in its authentic K5 collapses to the single high equator triangle with genuine vacuum links on the remainder. Its magnitude is the earlier positive ordinary triangle U_h, with the fixed finite gamma large-spin asymptotic U_h~c_gamma d_h^-5/2. At each center the active graph is precisely the real two-active-lateral-paths, one-direct-link theta with a vacuum third path. Its normalized scalar is the positive strict triangle Gram Q(h_leaf1,h_leaf2,0;h_center). The previous separated square companion established the true fully integrated fixed-real-gamma lower Q>=c_gamma J^-11/2: B3-to-B4 polar tail, exact minimum-K modified Bochner connection variance, and positive Gram mean-value inequality. Both inputs apply uniformly to these actual compatible strict triangles. The component's magnitude at j=0 is therefore at least the product of its two U factors and one Q factor. There is no unknown signed local K4 amplitude or remaining radial cancellation at j=0.

There are 16 leaves and 8 centers across the genuine eight physical paths. The outer slice face product w(m) contains exactly sixteen nonzero dimensions comparable to J, hence w(m)>=cJ^16. For the common radial j=0, the weight d_j^14=1. Keeping this term of the actual nonnegative full sum yields
    <m,T_h m> >= c J^(16 -16*(5/2) -8*(11/2))
              = c J^-68 .
Since the physical T_h is compact and self-adjoint, the positive Rayleigh quotient on a unit state implies a genuinely POSITIVE spectral eigenvalue at least this size. This is stronger than the previous offdiagonal norm comparison and uses the same separated growing-h family. The upper for the entire Hilbert space remains J^-1/288 polylog. The significant new result is a noncanceling positive spectral-end lower, not resolution of the near-peripheral rank or normalized propagator in the joint continuum limit.

Verification: SeparatedPathCoverReturn.lean checks all real path/edge/area incidence data and exponent/parity arithmetic. separated-path-cover-return.py was independently executed and checks the full path cover, connected inactive graph, strict reference area triples, and exact cap color routing for an integer separated example. The prior exact vertex estimates and the signed physical orientation analysis here remain analytic statements separate from finite kernels.
