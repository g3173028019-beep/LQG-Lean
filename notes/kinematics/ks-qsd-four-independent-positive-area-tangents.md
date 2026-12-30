[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Four independent initial physical area rates on the same positive-frequency QSD tetrahedron

A nonzero drift on one face alone leaves open whether it is only a common dilation, or conversely only a redistribution of fixed total area. Both possibilities are now excluded in the chosen regular single-star clock. Physically valid positive density operators realize an isotropic expansion/contraction mode AND an independently oriented traceless shear of the four genuine inner radial cut areas. Their convex combinations contain an open four-dimensional neighborhood of zero initial velocities. This is not a claim of arbitrary trajectories or a new classical Hamiltonian.

For a real vector b of weights let X_b=Σ b_i X_i with true additive end charges on the four old germs. The grouped coherent calculation of the single-star certificate applies verbatim, now with A_b=Σb_i A_i, G=A_b E and H=A_b T+T A_bᵀ. The measured old normals in order 0,1,2,3 are (−1,−1,1),(1,1,1),(1,−1,−1),(−1,1,−1). Every A_i is the left/opposite-right endpoint action with its actual old F_i. In particular a chosen area combination need not act on mutually conflicting wedges. To bound the norm of the one-append term write k_w=||G_w||. Then
    ||Σ S_a G_a||² ≤ Σ_w k_w² + 2 max_(w∥v) k_w k_v.
Indeed F*F is its scalar diagonal plus the self-adjoint exchange between the two corresponding complementary ranges. Different complementary pairs act on orthogonal range sums; within a pair each of the two terms has norm at most k_w k_v. The earlier two-append bound 2||H||_F still holds. These are full-Hilbert norm bounds, not projected estimates.

For the trace b=(1,1,1,1) use the six coherent-coordinate rows
    (0,−101,35,0), (0,35,0,101), (0,0,−101,−35),
    (0,0,101,−35), (0,−35,0,101), (0,101,35,0)
with denominator 250. For the shear b=(1,−1,0,0) take
    (0,−23,23,−28), (0,20,14,35), (0,14,−35,−20),
    (0,14,20,−35), (0,−35,14,20), (0,30,30,0)
with denominator 100. The Cartier–Foata trace-series denominators times 250⁴ and 100⁴ are 13160428 and 687682 respectively; the series in each case converges beyond t=1. There is no spectral eigenstate or missing angular population assumed. All physical ordinary couplings |r|≤1/9, including the original regulator, are covered.

As before use a positive-gap smooth f=0 below 1/2000 and 1 above 1/1000. The exact moment contractions give the following *uniform* bounds. For the trace the rejected first moment q of 1−f is <79/1000, sqrt(q(1−q))<27/100, initial <C_b>≥3.12, sd(C_b)<3.26 and ||C_b||<9.4. For shear the respective numbers are 77/1000,267/1000,2.742,2.902,8.88. To check the norm bounds independently, the two G squared bounds from the complementary-range inequality are 16 and 13; the respective ||H||_F² are 309/32 and 223/16. The full one-/two-letter Grams and one-sided energy bound are enunciated in the finite certificate. Keeping the entire nonpositive-tail correction gives
    ⟨f k,i[L,X_trace] f k⟩ ≥ 3101/25000,
    ⟨f k,i[L,X_shear] f k⟩ ≥ 2697/31250.
These use two different actual preparations, not simultaneous evaluations on an unspecified common spectral eigenpacket. By the K D+D K identity and the two preparations u±Ku/√6 from the preceding packet, some normalized positive-band state has |Σ d_i|≥ (3101/25000)/(4√6); another has |d₀−d₁|≥(2697/31250)/(4√6), where d_i is the actual √L-clock velocity of X_i. No replacement by a classical scalar frequency is used.

## Turn these two scalar observations into independent directions with positive preparations

For every permutation π of the four regular tetrahedral germs the orthogonal O_π satisfies O_π F_i=F_π(i), det O_π=sign π. On new angular triplets use the *proper* rotation R_π=(sign π) O_π and invert the based arclink if the ordered end labels reverse. Scalars remain unaltered by both. This signed letter permutation W_π respects the actual trace relations and the complete E,T tensors. Endpoint charge covariance is
    W_π X_i W_π*=sign(π) X_π(i).
The independent stock check uses the three generating transpositions on the full angular tables; qsd_one_star_shape_tangent.py also checks all 24 permutations on all four endpoints and all ordered physical tensor entries. These transformations act on the labeled angular Hilbert space at fixed old geometry; they need not be declared gauge equivalences of exterior markings.

For even π apply W_π to initial data, permuting its velocity vector d. For odd π set J_π=W_π K₀, with K₀ quaternion-coordinate conjugation. It is antiunitary, preserves L, sends X_i to X_π(i), and maps the velocity vector to MINUS its permutation. These statements extend to positive mixed initial data. All subsequent evolutions still use exp(−iτ√L). Thus:

* Average a state with nonzero Σd_i over proper tetrahedral relabelings (the transitive Klein four already suffices). Its velocity is precisely (h,h,h,h), |h|≥(3101/25000)/(16√6). Applying any odd J_π gives the negative vector. These are genuine all-face equal rates, not an observation that only the total area changed.
* From the state with d₀≠d₁, take the equal positive mixture with its J_(01) transform. The velocity is exactly (s,−s,0,0), |s|≥(2697/31250)/(8√6), with zero trace. The proper rotations act transitively on the twelve ordered distinct face pairs, hence yield both signs of s(e_i−e_j) for every pair. Negative probabilities or subtraction of physical states are not used.
* For an intended small rate vector y put m=(Σ y_i)/4 and write
       y=m(1,1,1,1)+Σ_(i=0..2) (y_i−m)(e_i−e₃).
  If |m|/|h|+Σ_(i=0..2)|y_i−m|/|s|≤1, mix the appropriate signed preparations with those very nonnegative weights and assign the rest to the zero-rate equal mixture. This is an explicit four-dimensional open neighborhood of attainable initial rates in the same positive subspace and at the same regular classical outer shape.

Each differing mixture is allowed to encode different microscopic initial phases and angular information. No equality of all microscopic initial joint probability laws between all four modes is needed or implied. The previous one-face antiunitary comparison separately gave a pair with exactly the same single-face *entire* initial law. These are initial area directions, not freely steerable GR shear in time. At sufficiently large true depth and old spin the strict nonzero trace and shear witnesses persist; exact orbital equalities refer to the regular limiting operator, not an assertion of an extra unproved symmetry of every finite-spin exterior. The normalized squared-area scalar-field-time slopes and normalized AL-area initial slopes inherit the corresponding directions by the previously derived scaling.
