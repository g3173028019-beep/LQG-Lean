[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite physical Han regulator lifts *all* charged zero modes of the self-dual magnetic background downward

Fixed unit physical T⁴, all periods N even, a=1/N on the actual Han
diagonal N~exp((3π²/11)m), fixed q>0 in the physical band. Choose
k₁₂=k₃₄=k, k=1 or 2, all other flux zero, with zero flat holonomies.
Use the full stationary constitutively corrected backgrounds of
continuum-han-stationary-twisted-background.md, not an uncorrected
uniform lift in the k=1 case. Their limiting YM field is the reducible
constant self-dual F₁₂=F₃₄=iσ₃ B, B=πk. Its continuum charged
second variation has NO negatives. At every sufficiently large FINITE
regulator the true Hessian of −log|W| has index exactly 4k²: FOUR for
the rank-four projective half-charge field (k=1), SIXTEEN for the
ordinary SU(2) charge-two field (k=2). In the charged, transverse
compact sector, after dividing by m and using the physical L² link
norm, all these negative eigenvalues approach ZERO FROM BELOW.
This is not a vacuum-weight result or an instability of the
continuum self-dual Yang–Mills field.

## Actual centered-action expansion on smooth link tests

For a smooth finite-dimensional family of connections on the fixed
(SO(3) projective for k odd, SU(2) for k even) bundle, assign link
parallel transports in chosen frames, lifted using the possibly
nontrivial prescribed central sheet. Set S_m=−log|W|/m, removing
constants independent of the family parameters. The exact plus
stiffness s_m=L''_{+,m}(0)=m+κ(t)+o(1) must NOT be replaced by m
at the next mesh order: 1/m is much larger than a². On such paths,
initially disregarding the central sheet displacement (handled below),
with two parameter derivatives one has
 S_m=(s_m/m){S(A)−a²/24 ∫ Σ_{i<j}Σ_{l=i,j}|D_l F_ij|²}+o(a²),
 S(A)=½∫Σ_{i<j}|F_ij|²,   |X|²=−tr(X²)/2.
To verify the coefficient, radial gauge at the geometric center of
a face permits conjugating its based holonomy without changing its
radial loss. In the coordinate ij plane the radial gauge identity
writes the two connection components at each point as scalar multiples
of the same radially transported curvature integral, so [A_i,A_j]=0
there. Thus the ordinary single integral around the square equals the
area integral of radial-gauge F_ij. The leading line densities are all
multiples of F_ij(center), so path-ordering commutators first contribute
O(a⁵) to the logarithm. Along a ray the derivatives of the transported
curvature are the corresponding directional covariant derivatives.
Symmetry and the centered second moments give the logarithm
 a² F_ij+a⁴(D_i²+D_j²)F_ij/24+O(a⁵).
These bounds hold also after two smooth parameter derivatives.
The true all-spin L=s_mθ²/2+O(mθ⁴) has uniform required derivatives
by the actual occupation bounds; its summed quartic is O(a⁴).
For the periodic smooth invariant densities the centered shifted
lattice sum has superalgebraic error (periodic Fourier quadrature).
Integrating the cross term by parts gives the sign in the expansion.

## Half-charge sheet: correction remains o(a²) even on the true saddle

The constituent signed spin curvature difference |L''_−(0)−s_m| is
O(1), and the negative sheets occupy only O(a²) fraction of squares.
Constant central normalizations are ε-independent; the smooth residual
angles and their first two parametric tangent vectors are O(a²). Thus
replacing the minus stiffness on the sheet by s_m costs O(a²/m) in
the C² family expansion. For each charged plane the actual stationary
constitutive displacement has θ₊=Ba²+D, D=O(a⁴/m), θ₋=Ba²+(1−N²)D.
Realize it on periodic links by multiplying the smooth transports on
the left by diagonal angles δA_y(i,j)=iD; δA_x=0 except on the last
x-strip, where δA_x(N−1,j)=−NjD. Its curl is D off the double corner,
(1−N²)D at that corner (core strip_curl). Repeat in the other plane.
The link displacements have sup O(a²/m), site mean O(a³/m);
absolute curls have mean O(a⁴/m). After factoring center signs, the
logarithm of each resulting face differs from the smooth face by at
most C(|curl δA|+a Σ_face|δA_e|+Σ_face|δA_e|²), also through two
family derivatives (those on the fixed curl vanish). Indeed in
smooth local trivializations, the four diagonal corrections may be
commuted together with local transports I+O(a), including O(a)
parameter derivatives. The base chart transitions are Cartan; choose
these trivializations once, before perturbing the connection, so the
diagonal correction direction is unchanged even at wraparound. The
mean of this bound is O(a⁴/m) and its sup is O(a²/m). All smooth
face log tangents through order two are O(a²). Hence summing their
loss changes by O(a²/m)=o(a²) through two derivatives. This constructs
actual link paths through the true odd saddle and proves the SAME
next-order calculation at both selected saddles.

## Strict down-splitting and exact count, not only a zero-mode test

In charged upper-right coordinates E(z)=[[0,z],[-conj(z),0]] the
strength is b=2B. Each plane has k scalar Landau ground sections by
the torus Fourier/ladder calculation of the full-magnetic-index note.
The product has k²; writing P_ij=D_i−iD_j they lie in both kernels.
Gauge-fixed scalar eigenvalues (2n+1)b+(2r+1)b shift by ±2b in the
two circular vector polarizations per plane. There are no charged
negative continuum directions and precisely 4k² real zero modes:
 u₁=ψ, u₂=−iψ, u₃=η, u₄=−iη,
where ψ,η independently vary over the joint k²-complex-dimensional
lowest space. These are transverse and δF₁₂=δF₃₄=0. At the self-dual
covariantly constant background, S''=0 on this space, while the
second derivative of the correction in S_m is
 −(s_m/m)(a²/12)∫Σ_{ij,l}|D_l(δF_ij)+[u_l,F_ij]|².
The terms from 12 and 34 already sum to 4B²||u||² (core
charged_bracket). Others are nonnegative. Uniformly on its finite
unit sphere the actual second variation is ≤−a² B²/3+o(a²). Smooth
edge derivatives have physical L² norm tending to ||u||, and at an
exact saddle acceleration contributes zero. This gives a strictly
negative 4k²-dimensional test space; the bound stated here is not an
identification of every individual finite eigenvalue coefficient.

There are no hidden other negative directions. The boost block has
the same strictly positive uniform gap as in the full-magnetic-index
note, including on minus sheets. The neutral Abelian curl connection
block has weights L''_σ>0. Charged gauge directions can again be
eliminated by adding the positive discrete divergence form. Every
actual adjoint plaquette is I+O(a²), the signed center dropping out,
so the same discrete div-curl Gårding and local Rellich estimates
apply. The smooth adjoint shifts and the corrected odd shifts differ
in operator norm O(a²/m), o(1) after division by a; the residual
logarithm divided by a² differs in sup by O(1/m). Thus the earlier
liminf argument gives the same charged gauge-fixed continuum form.
A subsequence with 4k²+1 normalized orthogonal negative eigenvectors
would yield a 4k²+1-dimensional continuum nonpositive space,
impossible. A negative eigenvalue bounded away from zero below along
a subsequence is excluded by the same compactness and continuum
nonnegativity. The two estimates prove the index and its vanishing
normalized splitting, not an order-a² lower bound on every eigenvalue.
Stock 66acee94 checks the finite correction strip, charged norm,
multiplicities and rational coefficient; the smooth, discrete
compactness and spectral joins here are analytic, not Lean receipts.
