[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A measured subextensive shape of the actual Han integral: four winding holonomies and a logarithmic toron shell

Let C be a fixed even rectangular four-torus of lattice periods ≥2,
V sites, A=3m+1, same real γ, fixed t with 0<q=|η(t)|<1/50000, and
true face identity normalization. Then for the ORIGINAL SIGNED model

 Z_m(C) ≍_C m^(−15V+3/2) log m,
 R_C(2C)=Z_m(2C)/Z_m(C)^16 ≍_C m^(−45/2)(log m)^(-15).

This is an actual evaluated pressure-free ratio up to finite positive
multiplicative constants, not a new sufficient condition. Unlike the
extensive one-loop determinant, the extra log m is compulsory. The
raw face normalization would cancel in R anyway. The physically
different order of limits matters: fixed lattice periods shrink to
ZERO physical size in Han's running. Even a genuinely growing family
with V log(2L)=o(log m), L=max period, obeys R_C(2C)=m^(−45/2+o(1));
this STILL does not give the answer at L~exp((3π²/11)m). The surviving
unknown is the latter actual FINITE PHYSICAL shape/uniqueness, not
whether a microscopic finite-cell double ratio can be evaluated.

## Remove all contractible link variables by a real Haar-preserving triangular change

For the UPPER start from the true angular/radial caps proved earlier.
With d the distance in SO(3) and W_p the bare compact holonomy, the
inequality d(W_p,1)²≤C[(1−|τ_p|)+Σ_{v∈p}min(D_v,1)²] permits
retaining a fixed simultaneous fraction of both penalties for compact
angles while keeping independent integrable radial caps. The seven
genuine H³ boosts at every site cost ≤C m^(−21/2); spread the
finite 24 corners among the penalties. Thus the whole absolute
partition is at most C^V m^(−21V/2) times the compact projective
integral of exp(−c m Σ d(W_p,1)²). The projective Haar here is the
pushforward of the normalized SU(2) Haar, not a change of physical
model. For a LOWER we will explicitly lift a positive subset.

Gauge a nonwrapping axial spanning tree to I using the actual compact
vertex gauges. In coordinates 0≤x_i<n_i its positive nonwrapping
edges in direction j with x_i=0 for all i>j are the tree: target
vertex x+e_j is in bijection with vertices other than the origin by
its largest nonzero coordinate. Unused vertex Haar integrates to 1.
Of the 4V−(V−1)=3V+1 surviving links exactly four winding variables
H_j will be kept, one +j wrap at transverse origin per direction.
For each other link choose a DISTINCT pivot plaquette:

1. For a nonwrap +j link choose the largest i>j with x_i>0. The
   square from x−e_i to x in directions i,j has two nonwrap +i
   tree edges. It expresses the new j edge by its pivot square and
   the j edge one step closer to the axial hyperplane (order by
   Σ_{i>j}x_i). All such squares are nonwrap, and the chosen edge
   is the j edge with larger displacement in its unique highest
   transverse i direction, so the pivots are distinct.
2. For each j, order its wrap edges by a nonwrapping transverse
   spanning tree rooted at 0 in the three other directions. The
   reaction square of adjacent wrap edges uses two transverse
   NONWRAP edges already recovered in step 1. This pivot wraps only
   in j, so none is used twice nor collided with step 1.

Each pivot replaces one compact link by left/right product of fixed
preceding links, itself or its inverse. The resulting finite product
Haar is EXACT independent Haar on 3V−3 selected face products U_a
and the four H_j. No globally smooth logarithm and no assumption of
commuting winding holonomies. At U_a=I, every nonwrap link is I,
every j-wrap is H_j, and the only possibly nontrivial squares, at a
pair of wraps, are genuine commutators [H_i,H_j] or their inverses.
There is at least one such square for each of the six pairs.

By bi-invariance/word telescoping the compact action S=Σ_p d(W_p,1)²
satisfies, with A₀=Σ_a d(U_a,1)²+Σ_{i<j}d([H_i,H_j],1)²,
 c(1+L)^(-K) A₀ ≤ S ≤ C(1+L)^K A₀
for a universal finite K, e.g. increasing K to 12 suffices. Indeed
nonwrap reconstruction needs ≤4L pivots, each wrap needs ≤4L
transverse lifts times O(L) pivot factors. All unselected words thus
change from their U=I value by ≤CL² max_a d(U_a,1); there are ≤6L⁴
of them. Conversely each U_a is an actual measured square, and one
observed double-wrap square per pair controls its winding commutator
up to the same word-length error. This gives the uniform polynomial
comparison in both directions, not a singular Hessian argument at
just one flat connection. In particular no hidden Gaussian directions
are lost at a torus cycle.

## The singular winding integral, including all signed SU(2) lifts

Set I(M)=∫_(SO3^4) exp[−M Σ d([H_i,H_j],1)²]dH. Then
 I(M) ≍ M^(−3) log M as M→∞.
Lift to unit quaternions H_i=(s_i,x_i), s_i²+|x_i|²=1. The exact
scalar part of the commutator of two is 1−2|x_i×x_j|². Distance to
the projective identity squared is bounded above/below by constants
times 1−|1−2|x_i×x_j|²|. Outside any fixed small neighborhood of
its two central possibilities the action is bounded away from zero;
there are only six pairs. First consider the all-plus commutator
branch. The action there is comparable to Σ|x_i×x_j|². If max|x_i|
≥r₀ fixed, align the largest with an axis; the components of each
of the three others perpendicular to it cost two Gaussian directions.
Indeed writing (s,x_parallel)=sqrt(1−|y|²)(cos α,sin α), x_perp=y,
the S³ Haar is constant times dα d²y. The contribution is O(M⁻³).

Near all central generators take a dyadic shell ρ≤max|x_i|≤2ρ,
ρ≪1. The largest generator contributes O(ρ³). For each other,
its axial parameter has length O(ρ) around a central chart, and its
two perpendicular components have Gaussian cost ≤C/(Mρ²). Hence
for ρ≥M^(−1/4) the whole shell contributes ≤C M⁻³ independently
of ρ; the smaller central ball has volume O(M⁻³). There are O(log M)
shells. For the matching lower take the FIRST reference generator
in a shell radius [ρ,1.1ρ], the other three axial components in
[ρ/4,ρ/2], all three transverse discs of radius c/(sqrt(M)ρ) at
ρ≥2M^(−1/4). Then EVERY pairwise cross product is O(M^−1/2),
and Haar mass is ≥c' M⁻³ per disjoint shell. Use all positive SU(2)
scalar branches for this lower. This is the marginal rank-one cone
of four 3-vectors, not an isolated Gaussian flat connection. Compare
the distinct noncompact bosonic-matrix integral and critical SU(2)
dimension discussed by [Austing–Wheater, hep-th/0101071](https://arxiv.org/abs/hep-th/0101071);
we used the actual compact group commutators here.

There are also genuine flat SO(3) configurations with two SU(2) lifts
anticommuting. They do not produce a larger term. For a selected
near-minus pair h,g the actual defect is comparable to
 1−|x_h×x_g|²=s_h²+s_g²−s_h²s_g²+(x_h·x_g)².
Thus the pair is at squared distance at most C times this loss from
an EXACT orthogonal pair of unit purely imaginary quaternions; its
three transverse variables s_h,s_g and relative-axis tilt integrate
with O(M^(-3/2)) cost. The common projective centralizer of that
exact pair is the finite Klein four group. At each such g the two
linearized commutators are the operators 1−Ad(H_i) on the tangent
Lie algebra (up to isometries). Two orthogonal half-turns have no
common invariant vector, so their squared operator sum is strictly
positive; compactness gives a uniform lower to squared distance to
the finite centralizer, and rotating the pair does not change the
constant. Replacing the actual pair by its nearest exact pair changes
both commutator distances by ≤C times the pair error. Thus the FULL
action controls simultaneously the three pair normals and, for each
of the remaining two generators, its distance squared to those four
points. These two Haar factors cost O(M⁻³), i.e. the total of this
stratum is O(M^(-9/2)). This accounts explicitly for all projective
topological types. It would be incorrect to Gaussian-integrate only
noncentral commuting torons and omit the logarithmic corner.

## Return to the true signed Lorentz amplitude, with growing-size errors

Each of the 3V−3 selected compact faces gives Θ(M^(-3/2)) in the
upper comparison at M=c m/(1+L)^K; the four residual cycles give
the I(M) just derived. For the lower restrict selected SU(2)
plaquettes to I-balls of radius 1/sqrt(M'), M'=C m(1+L)^K, and
choose the all-plus toron shells in that same estimate. The word
length bound puts every ORIGINAL compact face within C/sqrt(m)
of +I even when its links themselves or the winding scale are NOT
that close. Put every one of the seven actual boost variables at a
site in a ball of comparable width m^−1/2. On each such face the
real fundamental gap is O(1/m): it attains its extremum at a central
face and zero boost, with uniformly bounded fixed-spin second
partials even at arbitrary constituent compact links. The true
higher-spin occupations are bounded-away-from-zero relative to that
fundamental weight on the chosen good branch, by the existing real
central-row estimate. The resulting signed integrand is ≥c^V there.
Fixing SU(2) rather than projective lifts costs at most C^V, already
in this bound. The boost pocket contributes ≥c^V m^(−21V/2).

Why restricting to this positive pocket gives a SIGNED lower:
on the whole fixed sufficiently small good-angle and good-boost
region all plaquette nearest-center signs form a Z₂ 2-cocycle, by
the six-face cubical Bianchi identity. The parity of its TOTAL
negative count is even on an all-even torus: the sum of all parallel
ij torus planes pairs with that cocycle as the parity of the number
of transverse planes, which is even. The local true signed central
coefficient has one fixed sign on the minus branch and positive sign
on plus, so the original complete product is nonnegative there.
The complementary absolute contribution is ≤V C^V exp(−c m) by
one true fixed-size bad angular or radial mark and the unmodified
integrable Lorentz envelope. It is negligible compared to the stated
positive pocket for fixed volume, and also uniformly when
V log(2L)=o(log m). Thus no lower for an unsigned replacement has
been passed off as the signed result.

In logarithms, uniformly on even boxes in that slowly growing range,
 log Z_m(C)=(−15V+3/2)log m +log log m + O(V log(2L)).
Indeed the three power costs in half-units are 21V + (9V−9) + 6 =
30V−3. Explicit polynomial comparisons in L change each such Gaussian
log cost by O(log(2L)), and log log M=log log m+O(1) here. This proves
the double-shape conclusions, including the fixed-C logarithm power
−15 (not resolved as a subleading coefficient if V log L dominates
log log m). In fixed C the winding generators in fact concentrate
at the projective identity but not inside a constant multiple of
m⁻¹⁄⁴: the two excluded scale ranges each contribute only O(m⁻³)
to I(cm), versus its m⁻³ log m lower. This is genuine finite-volume
signed behavior since the full negative part here is exponentially
negligible. It is not evidence that physical-size torons are absent.

Stock 34460c30 checks the exact normalized quaternion plus/minus
commutator scalars and the physical powers in the ratio; the triangular
Haar, marginal shell and physical signed joins are the analytic proof
above, not a kernel certificate for a complete functional integral.
