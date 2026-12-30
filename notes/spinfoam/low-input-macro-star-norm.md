[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Relative suppression from the entire small-nonmatched-spin input subspace, including all its shapes

The full paired one-band estimate has an operator extension beyond the original fixed bivalent ray. In the genuine matched growing-h band, let L_K be the complete physical input subspace with the 12 matched slice colours fixed at their a_e, each of the other 24 slice dimensions ≤K, and **all** its input shape tags retained. No constraint is placed on their arbitrary entanglement. Assume K≤c₀J for a sufficiently small fixed constant c₀, and let P_star be the actual outgoing uniform all-middle-star colour family of the preceding full metric propagation proof. For the genuine unmeasured full operator,

    ||P_star (T_h/ρ_h) L_K|| ≤ C_gamma K^74 J^(-3/2) polylog J.              (1)

Hence even a whole slowly growing low-spin input family K=O(J^ε), 0≤ε<3/148, has vanishing normalized direct operator coupling to the reached macroscopic uniform star family. This is a conservative absolute bound on that physical off-block, not a statement that all dynamics remain in L_K. In particular it helps delimit when the existing strictly nonzero multi-band geometric bridge can have sizeable weight.

## 1. Same full local K5 gains for each fixed input and nonmatched side tag

Fix any one of the allowed input spin label lists and one unit orthonormal product input tag. Fix also each actual nonmatched side tag momentarily to one physical normalized basis element. They will all be restored. Then B (macro outgoing cap) and C (matched side) are again the only free local indices, and the 12 physical matched-side identities sew the same disjoint pairs as before. The root A now has two macro labels h=a and matched input a, and two input nonmatching labels of dimension ≤K. Root A itself is an arbitrary normalized four-valent invariant selected in the full input basis; we do NOT assume it is a bivalent cup. In the B,D | C,E root pairing (for the local op norm), each pair couples one true macro a and one small input. Every admissible recoupling spin s obeys s≥a−m≥cJ directly by the compact triangle inequality since m is small. The root matrix op norm is therefore ≤C J^-1/2 for ANY normalized root tag, by its disjoint intermediate-spin blocks and their normalized 1/√d_s factors. This is the exact large-small bound, stronger than the rough quotient d_small/d_large. The HS case root op bound is ≤1. Every complementary rim edge and all its actual per-site maxima remain exactly those in bivalent-macro-vertex-max-norm.md, because the changed small input wedges AD,AE are root spokes and not among the complementary four sites.

Thus for each FIXED input tag and nonmatched side tag list, the uniform local paired H op/HS gains and the whole fixed-radial sewn output tensor norm are bounded exactly as before. The fixed arbitrary input basis does not change the root operator estimate, and its finite size will be restored separately. The output contains all its matched side identities and all exterior shapes.

## 2. Restore the true radial bounds and costs

Each now-four-leg genuine nonmatched side has labels (m,n,r_v,r_i) with input m small and output n macro. Its SU2 invariant forces

    n≤m+r_i+r_v,   r_v≤m+n+r_i,   r_i≤m+n+r_v.

Thus if both radial dimensions are below a sufficiently small fixed multiple of J the first inequality is impossible, since m≤c₀J. The moderate radial hierarchy still requires at least one log H+O(1) on each nonmatched edge. When one radial is below the low threshold, its large neighbor is in the exact interval n−(r_low+m) ≤r_high≤ n+(r_low+m), of integer count at most C(1+r_low+K) ≤ C K (1+r_low). Enumerate all actual low radial labels first as before; high-neighbor conditional counts therefore increase by at most K per vertex. The complete graph has 14 such vertices, so a uniform whole counting penalty K^14 suffices (possibly much larger than needed). If any high radial is arbitrarily above J, the connected genuine nonmatched graph still bounds every neighboring difference by n+m≤C J. All radial logs then share their largest scale up to bounded differences; the prior high tail independent count and J^-50 geometric summability remain valid untouched. No physical large radial or virtual boost degrees are cut.

The ordinary input half-face factors now add at most K^12 (24 formerly vacuum input colours to the power 1/2). Each of the 24 actual internal nonmatched-side spaces has invariant dimension at most K, since its four-leg space dimension is bounded by the smallest spin dimension. Summing every one of those basis tags by the triangle inequality costs at most K^24 for a fixed input product tag. This crude finite rank bound does not affect the genuine side identity; all signs and contractions are retained except in the absolute upper. The matched-side sums remain the exact matrix sewings, not a product of scalar entries. The physical input cap tag dimension at one tetrahedron is also ≤K, so the whole input tag dimension at fixed colours is ≤K^24. Use the Hilbert-Schmidt/column bound to recover the operator norm for all input entanglement, at most K^12 further. There are ≤K^24 input spin lists (only the 24 ordinary nonmatched spins vary), another K^12 when recovering the operator with input-colour orthogonality. The complete fixed-macro-output-colour operator norm from L_K therefore satisfies

    ||P_m T_h L_K|| ≤ C K^(12+14+24+12+12) J^-50 polylog J
                      = C K^74 J^-50 polylog J.                      (2)

All factors refer to actual independent finite choices, including the genuinely complete side tag spaces. There is no summation over an auxiliary angular rank in lieu of physical degrees, no intermediate projection and no numerical spin cutoff. The crude local finite-dimension costs deliberately avoid claiming optimal ε.

The uniform macro star family has O(J) distinct complete output colour lists, orthogonal in the actual Hilbert space, so summing the squared output block norms of (2) gives upper C K^74 J^-99/2 polylog. Use the previously proved actual full bivalent diagonal ρ_h≥c_gamma J^-48, independent of K. This proves (1). In particular the relative suppressed coupling is not inferred from comparing two unknown full-sector pressures. The one-way fixed-block bound itself is uniform real gamma; the relative constant depends on the fixed finite gamma of the proven bivalent lower.

## 3. Implication for actual unrestricted histories

Let Ψ_n=(T_h/ρ_h)^n u₀ be the ACTUAL full (not projected) depth-n vector. Its norm is ≤1 by the true spectral normalization. Decomposing the previous vector into the two exterior subspaces as an estimate, with S=T_h/ρ_h, gives

    ||P_star Ψ_(n+1)|| ≤ ||P_star S L_K|| · ||L_K Ψ_n|| + ||(I−L_K) Ψ_n||.

Hence if this macroscopic outgoing family has order-one normalized weight at some depth, already at the preceding true depth there must be order-one support outside the whole low-colour set when K=O(J^ε), ε<3/148. It cannot be supplied solely by a large number of newly chosen small input shapes or their entanglement. The result is compatible with the explicit exact finite-label nonzero geometric bridge and all sufficiently-large odd-depth route: their relative weights may decay. It is not a proof of the converse (support outside L_K does not guarantee any metric propagation), not a bound on the unrestricted transfer for intermediate sectors outside L_K, and not a claim that low-sector measured iterations are physically equivalent to full dynamics. No principal eigenfunction's geometric shape distribution is inferred.

Verification: LowInputMacroStarNorm.lean checks the actual large-small root interval, true four-side interval and no-two-low condition, and the exact exponent ledger 12+14+24+12+12=74. The stronger integrated sitewise maximum bound and connected true 24-cell enumeration are the preceding verified results. No new numerical noncompact cutoff or full build was used.
