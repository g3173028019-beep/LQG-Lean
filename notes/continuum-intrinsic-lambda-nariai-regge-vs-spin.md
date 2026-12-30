[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nariai does have a proper metric Regge saddle: solve the eight original Dirichlet rows and compare the twenty-four true face-spin rows

Continue the 16-simplex five-color ball in `continuum-intrinsic-lambda-nariai-boundary.md`. A finite real common dS₄ development for the measured Nariai boundary was excluded even with unspecified interior rods. This does **not** mean that the length Regge model fails to have an Einstein response. For every sufficiently small physical h there is an exact inversion-symmetric local solution of all eight curved length-Regge equations at this boundary. Its twenty-four original hinge deficits are all nonzero at order h². This is the difference between a variational equation projected onto rods and the separate spin-stationarity equations of the intrinsic cosmological model.

## Nonlinear centered branch and its four unknowns

Measure squared lengths in units h². The curvature of an individual real de Sitter cell in these units is K_h=h²/3 (Λ=1 in the physical example). Use as reference the genuinely developed K_h curved cells with outer positions exp₀(±v_i), so their interior centered spokes are exactly v_i². Both the Nariai and reference boundary have simultaneous inversion symmetry. The leading perturbed boundary squares relative to the reference are h² b_ij+O(h⁴), equal for all four combinations of endpoint signs at this order, where
  b_ij=−W_ij/3,
  (b₀₁,b₀₂,b₀₃,b₁₂,b₁₃,b₂₃)=(1/9,1/9,641/18432,−2/9,−1985/36864,−449/36864).
This uses the actual Nariai curvature minus the isotropic curvature already inside each simplex; it is not a hand-chosen force on the spins. At higher order same/opposite-sign rods need not have identical perturbations; simultaneous inversion remains exact.

Under inversion the eight squared interior rods form four even and four odd directions. Restrict the four even coordinates to common opposite-edge squares, writing x_i for their first-order correction. Invariance of the action forces all four odd derivatives to vanish identically at each centered configuration, independently of whether its even equations hold. Equal opposite boundary shapes are not used to drop any original Euler row without this symmetry argument.

At the developed flat reference, the centered even Hessian is the explicitly summed 4×4 matrix
  H_ii=0;  H_ij=−5439/32 (0≤i<j<3),   H_i3=−256 (i<3).
Its determinant is −5,679,882,432. Two sum-zero vectors supported on the first three coordinates have positive eigenvalue 5439/32. On their orthogonal complement the two-by-two real symmetric block has negative determinant −3·256². Hence inertia is (3 positive,1 negative). By the real implicit-function theorem the four even equations have a unique local centered solution at the above Nariai boundary for every sufficiently small h. The odd equations vanish as explained; all eight length equations are solved. The strictly spacelike facets and proper branch persist by openness. No uniqueness among all nonsymmetric solutions, nor an explicit IFT radius extending to h=1/32, is claimed.

## Direct summation of the physical length and hinge equations

For verification, in each four-simplex compute its affine barycentric normal Gram h_ab and proper V; for hinge f opposite a,b one has sqrt(h_ab²−h_aa h_bb)=A_f/(12V). Using the same signed normal rapidity conventions as the 31-cell Hessian, a variation of squared edge s_ce gives
  δh_ab=(h_ac h_be+h_ae h_bc)δs_ce/2,
  δΘ_f=−(12V/A_f)[δh_ab−(h_ab/2)(δh_aa/h_aa+δh_bb/h_bb)].
The internal Euler differential at the flat development is Σ_f ∂_x A_f δε_f; all intrinsic volume/angle terms are accounted for by Schläfli. For the curved action at K_h, subtract the exact constant-curvature baseline before taking the h² derivative, so the flat reference Hessian gives precisely the first variation driven by W. Raw rational assembly in the companion covers all sixteen cells, both signs on every physical boundary rod and all twenty-four internal hinges. It does not input H, an eigenvalue assignment or the expected deficit rows.

In the even length equations Hx+G b=0 one obtains
  G b=(−160/9,68/9,20/9,0),
  x=(4352/48951,−2944/48951,−1408/48951,−1/96).
In physical units the squared-radius corrections are h⁴ x_i+O(h⁶). Thus simply keeping the eight geodesic radial rods of the Nariai sample fixed would not solve the metric field equations; the actual stationary rods respond.

For the internal hinge formed by the center and outer colors i,j, let k,l be the two omitted colors and A⁰_ij its positive initial unit-scale area. All four choices of signs yield the same leading normalized response:
  ε_(iσ,jτ)/(h² A⁰_ij)=256(b_kl−x_k−x_l)+O(h²).
The exact six leading values in order 01,02,03,12,13,23 are
  5413633/783216, 3350785/783216, −1670656/48951,
  −4382209/391608, 638720/48951, 1031936/48951.
Every value is nonzero. The tilted geometry is not normalized to give unit coefficients; their actual signs and magnitudes are outputs. Reciprocal shapes and Schläfli give the four zero length rows even though none of the original twenty-four faces is individually flat. The complementary-pair combinations ε̂₀₁+ε̂₂₃−ε̂₀₂−ε̂₁₃ and ε̂₀₁+ε̂₂₃−ε̂₀₃−ε̂₁₂ eliminate all four x_i identically, leaving 256 times the corresponding b combinations. This is a **two-dimensional boundary Weyl mismatch in this particular regulator/symmetry class**, not a derivation that the two numbers are the two universal propagating graviton polarizations.

The earlier exact Gram-rank condition is algebraic even after complexifying the ambient five-space: for four independent signed pair chords, the orthogonal complement is still one-dimensional, and the two product identities are still necessary. Thus a complex stationary contribution, if present, cannot be obtained by merely making the eight interior rods of a nearby **single constant-curvature development** complex while retaining a regular full-rank quartet and the exact symmetric boundary. Complex Chern–Simons variables need not be such a development. [Han–Pan's discussion of non-real critical continuations](https://arxiv.org/abs/2401.14643) motivates investigating that regime; no assertion of existence, action damping rate or dominance for this particular 16-vertex complex is inferred here.

Lean checks the exact even linear system and unique solution, signed determinant, six residual values and elimination of all four centered deformations; the companion computes the matrices from original oriented simplices. Establishing the nearby nonlinear stationary branch uses the analytic implicit-function and symmetry arguments, not a full Lean formalization of that theorem in a cosmological spin-foam path integral.
