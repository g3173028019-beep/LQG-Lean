[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Every equal-half Gauss node: the two volume prescriptions see different things

Units: J=σ/2, q_abc=J_a·(J_b×J_c), D_ab=J_a·J_b. Sum unordered distinct triples only, with fixed order on the edge labels. Distinguish signed Q_w=Σ w_abc q_abc from the unsigned RS radicand R=Σ |q_abc|. We use the project's graph-projective RS normalization V_RS=√(κ³R/8), not a sum of square roots. Assume κ>0.

On *three microscopic spin halves* with arbitrary entangled spectators (no Gauss assumption) the actual Pauli permutation formulas give 64q²=6I−8(D_ab+D_ac+D_bc) and 512q³=96q. The signed eigenvalues are therefore in {0,±√3/4} by Hermiticity; absolute value is exactly |q|=4q²/√3, not the absolute value of the expectation. Local identities are checked by HalfTripleAbsolute.square/cube.

For any N-legged gauge-invariant node with every j=1/2, 4Σ_a J_a²=3N so the square of the Gauss law gives Σ_{a<b}D_ab=−3N/8 on the entire intertwiner. Each pair enters N−2 triples. Consequently,
  Σ q² = N(N−2)(N+2)I/64,
  R = N(N²−4)I/(16√3),
  V_RS = √[κ³N(N²−4)/(128√3)] I.
The formula is nontrivial for even N≥4. No stationarity or averaging over shapes or tangents is used. Individual q² need not be scalar. It is the sum, and hence this RS observable, which cannot distinguish intertwiner shapes on these labels. In the open moment-curve embedding sign cell AL is identically zero on the same node, although no triple of rays is coplanar; RS is strictly positive. Do not extend this half-spin algebra to higher spins. At N=4 this gives R=√3, matching the directly measured tetrahedral block.

For the normalized trace on the actual Gauss space D=dim Inv((1/2)^⊗N), permutation symmetry gives Tr(q_123²)/D=3(N+2)/(32(N−1)). Substituting in the independent orientation-response result gives the explicit AL fourth moment
  Tr V_AL⁴/D=(κ³/8)² 3(N+2)/[32(N−1)(N−3)] Σ_{a<b<c<d}(w_abc−w_abd+w_acd−w_bcd)².
This is a trace moment, not the AL spectrum or a bound on the smallest nonzero eigenvalue. At N=4 maximal signs give Tr Q_w²/D=3. General circuit metric proof is in high-valence-orientation-metric.md.

Native full magnetic sum: HalfGaussRSRadicand.measured (0aea9302), via HalfGaussPairTrace.pair (21b2527e), TriplePairCounting (05dbd3b1) and named-placement MagneticHalfLocalVolume.square/cube (3305506e). For *every* Gauss wave and *every* spectator configuration s, Σ(8q_abc)² f(s)=N(N²−4) f(s). Local CFC, absolute value, and positive square root follow analytically by the finite-dimensional spectral theorem. No Mathlib CFC build claimed.

Further all-embedding spectral consequence: as |w|≤1 each |σ_Δ|≤4. The exact fourth-moment count thus yields
 τ((V_AL/V_RS)^4) ≤ 48/[N(N²−4)].
For any ε>0 the fraction, counted with multiplicity in the complete singlet space, of AL volume eigenvalues ≥ε V_RS is ≤48/[ε⁴N(N²−4)]. Uniformly in every physical ray geometry the typical AL/RS ratio tends to zero, though the statement is NOT operator-norm convergence. At fixed total area A=Nκ√3/2, V_RS/A^(3/2)=√(1−4/N²)/12 exactly. Under independent inversion-symmetric continuous tangent directions giving almost surely no coplanar triples (unrelated to the quantum flux normals), cross signs average to 0 by flipping a leg only on one triple, E σ²=4. The fourth moment ratio is then exactly 12/[N(N²−4)], not the upper bound.
