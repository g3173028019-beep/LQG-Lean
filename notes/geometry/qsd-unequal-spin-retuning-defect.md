[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What remains for genuine unequal-spin tetrahedral retuning: the actual scalar-block defect

The exact all-equal-spin factorization in qsd-klein-joint-retuning-stability.md removes the dangerous joint near-null inverse completely. For other four-valent surrounding stars, what can fail is not arbitrary independent T/T′ right-hand sides. The actual local words isolate a specific smaller defect, with rigorous regular-band estimates. This is a partial quantitative structural result outside the equal-spin family; it is not an assertion of full unequal-spin exact equal-Gram stability.

Retain genuine safe four-ray surroundings, old admissible spins of order k (not necessarily equal), and the chosen two nested independent scalar arcs. In the old-singlet and temporary-fundamental total-spin-1/2 chart write for either actual exterior volume function
     Δ_i=(F_i−F₀)P₀,   R_i=P₁ Δ_i,   S_i=P₀ Δ_i .
The Euclidean wedge vector data decode precisely the R_i by the same three-complementary-wedge geometric map, irrespective of old spin equality. The actual two internal K-commutator factors are unchanged by the Master exterior replacement. Since the outer orientation sum annihilates every constant-germ slot, the whole scalar double-arc compression therefore decomposes **exactly**
     B=L E + Z_H,   B′=L D + Z_M,
where L is the same true triplet-decoding/K-word factor of the equal-spin theorem, and Z_H,Z_M are the very same outer K words applied to the three scalar spinor differences S_i in the respective exterior orderings. These are not unconstrained correction matrices. The K-word scalar defect vanishes identically for all-equal spins by Klein symmetry.

There is a useful intermediate symmetry class: j₀=j₁=a, j₂=j₃=b (a≠b allowed). The double exchange (01)(23) acts on the old singlet space by the scalar sign (-1)^(2a+2b), independent of cut r since the two pair spins coincide. Thus its conjugation is trivial on the singlet block, and the actual volume shift projectors and surrounding orientation give
     P₀ F₁ P₀=P₀ F₀ P₀,   P₀ F₃ P₀=P₀ F₂ P₀ .
So only ONE independent scalar response survives, S₂=S₃ with S₁=0, in either exterior ordering. This precise beyond-equal-spin reduction may simplify future exact retuning tests; it does not by itself imply that this remaining defect is annihilated by the two K factors. In particular no unfounded tetrahedral exchange symmetry between different leg colors is invoked.

## Uniform regular-band size of the actual defect

On the old nonzero signed-cubic band |W|≥δ (all old spins comparable to k), use the genuine uniform smooth approximation/high-order off-band estimate of the stable-retuning packet. The first shifted-volume derivative is linear in the temporary fundamental S^a and acts as an old vector magnetic operator. Projecting on old total spin zero at BOTH ends kills it by SU(2) covariance, independently of the spin values. Equivalently P₀ Γ_k^a P₀=0 for every vector-valued germ derivative. The scalar difference P₀(F_i−F₀)P₀ therefore begins at order h² in normalized volume variables. Restoring the physical powers gives ordinary scalar differences O(h^(1/2)), Master exterior scalar differences O(h^(5/4)), on the regular band; this estimate is uniform in its growing dimension. The two actual outer K differences and their adjoints are O(1) on that band by the same uniform polynomial/smooth commutator cancellation already proved (no equality of old spins was used for those estimates). High-order regular localization across the finite words applies equally to their adjoints and the scalar projection itself. Hence for regular old output/readout ξ, writing the dimensionally normalized maps e=h^(1/2)E, d=h^(−1/4)D, b=h^(1/2)B, b′=h^(−1/4)B′,
     || (b*−e*L*) ξ || + || (b′*−d*L*) ξ || ≤ Cδ h ||ξ|| ,
as a norm in the FULL old source test space. This is a real correlation of the two density-ordering right-hand sides. The proof uses both the scalar response's first-order vanishing and the actual unchanged two K factors; failure of a scalar volume derivative term cannot create an O(1) normalized mismatch here.

Consequently φ_app=L*ξ ⊕J₂ξ has uniformly bounded norm for every regular input, obeys the exact grade-one scalar cancellation equations, and has these O(1/k) normalized grade-zero residuals. It need not be an exact physical point state: approximate old/Master annihilation alone, especially with the gaplessness earlier proved, cannot be upgraded to the exact projected norm.

## A precise exact stability criterion for the remaining defect

Let A_norm=[e d] on the actual finite two source copies, and
     r=((b*−e*L*)ξ,(b′*−d*L*)ξ).
This residual is determined entirely by Z_H,Z_M's scalar blocks and has the bound above. Exact joint compatibility is r⊥ker A_norm. If it holds, an actual solution is
     φ = L*ξ + (A_norm*)^+ r ,
with the original J₂ readout unchanged. The special equal-spin theorem has r=0 identically; here residual correction, not the whole curvature wave, is subject to the small singular directions. Write σ_i>0 for the actual positive singular values and v_i for the corresponding normalized right singular vectors in the source pair space. Then
     ||φ_min|| ≤ ||L*ξ|| + [Σ_i |<v_i,r>|²/σ_i²]^(1/2).
Consequently a verified bound σ_min^+ ≥ c h on the relevant compatible modes is already sufficient to keep the exact physical Gram uniformly bounded on the regular band, despite the O(h) near dependence proved earlier. More generally only the actual scalar residual's projection onto the small modes matters, not a worst-case independent right-hand side. The existing near-dependence theorem is an UPPER bound on some of these singular values; it cannot be used as this missing lower bound. Even the paired-spin reduction to one scalar germ matrix does not by itself give that bound or exact compatibility. Thus the unequal-spin obstruction is sharply identified and testable but not claimed solved. No new finite numerical spin case or arbitrary-input inverse estimate is inserted to disguise that gap.

These statements reuse the kernel-checked tetrahedral genuine orientation decode, actual singlet-vector selection, and uniform magnetic-gradient estimates of the preceding packets. The two-block symmetry, full scalar defect factorization, regular-band norm estimate and pseudoinverse criterion are analytic; no blanket native Lean theorem of the full QSD dynamics is asserted.
