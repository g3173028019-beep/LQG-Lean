[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# On genuine regular high-spin spectral support the original minimal and maximal signed primitive domains coincide, and the true common physical-clock and combined master kernels agree

The previous all-spin vector-square domain theorem proved exact inclusion of the genuine common Gaussian/Brown physical zero sector into the original combined scalar/vector master kernel. The reverse was missing, because a vector killed by the closed scalar/vector words is a priori only a DISTRIBUTIONAL zero of the signed quadratic primitives; their selected minimal closures might exclude it. The newly established actual full original scalar/primitive operator norms on regular spectral shells now remove this precise scalar-domain ambiguity for all states with genuinely noncollapsed spectral support, even without finite spin moments. More generally a quantitative condition on the high-spin collapsed tail suffices. This is a true statement at fixed graph and Planck about the original chosen closed HLL quantization, not just a statement about a regular semiclassical packet or a modified scalar operator. It does not assume that the regular support is invariant under the unrestricted physical free dynamics and does not classify the remaining collapsed sector.

## Actual finite-band signed words and cutoff commutator on regular support

Fix the original finite graph, β>0, physical ħ₀ and Λ=0. Use the preceding true dyadic regular spectral projection R=Σ_L R_L defined by the exact commuting elliptic spin weight and genuine signed AL cubic |Q_v|≥a L³ on every relevant high-spin shell. Include if desired any fixed finite spin region in R; adding finite bounded blocks does not alter the large spin estimates below. Let N'=1+max_e(2j_e) be the integer shell weight commuting with all these original shape projections, and equivalent to the preceding elliptic spin weight up to fixed graph constants. The actual original finite signed words shift N' by a fixed finite amount, and R commutes with every N' shell. On shells with N'∼J, the previous global regular dyadic estimates imply

    ||C_v R E_(N'∼J)|| + Σ_a ||D_{a,v} R E_(N'∼J)|| ≤ C J^(1/2),
    ||T_G,v R E_(N'∼J)|| + ||T_B,v R E_(N'∼J)|| ≤ C J.

This follows by covering the N' band by a fixed finite number of comparable elliptic dyadic shells. It is the norm of the full original signed word with all output spins included, not a regular output compression. All constants are fixed graph constants. On the unrestricted collapsed complement there are the previous global true polynomial bounds C_v=O(J^5), T_{G/B,v}=O(J^10), from the actual nested K commutator estimates at arbitrary degenerate volume.

Take a smooth scalar function f on [0,∞) equal to one on [0,1], zero on [2,∞), and let F_J=f(N'/J). These are genuine bounded finite-rank true spin cutoff operators, commuting with R and Gauss. For any actual finite-band word A₀ under consideration, its finite matrix component between N' shells k,k+d, |d|≤r, has commutator with F_J given exactly by the multiplier f(k/J)−f((k+d)/J). This vanishes unless the input is in [J−r,2J+r], where its absolute value is ≤C_r/J. Separate the finitely many shifts d; on each shift the input/output shells are mutually orthogonal, so the norm estimate is their supremum times the uniform coefficient envelope. In particular using the genuine regular shell norm just established, for every u in the Hilbert space,

    ||[T_{G/B,v,0},F_J] R u|| ≤ C ||1_[J−r,2J+r](N') R u||,
    ||[C_v,0,F_J] R u|| ≤ C J^(-1/2) ||1_[J−r,2J+r](N') R u||,

and analogously for the formal adjoints (same regular orders) and vector word. The commutators here extend as bounded finite-rank operators at each J: their finite input/output bands contain ALL true shifted outputs. Hence for an arbitrary Hilbert vector u supported in R these commutator errors go to zero, even if no spin moment is finite. The reason is the input tail norm in the first estimate and the additional scalar gain in the second. Outside R the global T primitive bound gives instead

    ||[T_{G/B,v,0},F_J](I−R) u|| ≤ C J^9 ||1_[J−r,2J+r](N') (I−R)u||.

This identifies a sufficient decay condition on actual collapsed tails. These estimates do not assert that R commutes with the original scalar or its local quadratic primitive; it only commutes with the exact diagonal spectral cutoff and is used on the INPUT, while every output is included.

## Minimal versus genuine maximal signed domains on these actual states

Let T₀ be either one of the original symmetric finite-test signed quadratic primitives T_G,v,0 or T_B,v,0 on the physical Gauss test space D, with true specified minimal closure T. Its genuine maximal distributional realization is T₀*=T*. Suppose ψ∈Dom T* and ψ=Rψ. Since F_Jψ belongs to finite tests, the exact adjoint test yields

    T₀ F_J ψ = F_J T* ψ + [T₀,F_J]ψ.                                (1)

For example pair both sides against any finite test φ; the distributional action on F_Jφ is legal since F_Jφ lies in D; the commutator term is the bounded finite-band boundary operator just proved. This identity is the true finite-word output, not a formal application of T₀ to an arbitrary vector. The first term converges to T*ψ in Hilbert norm since F_J→I strongly. The second converges to zero by the regular commutator estimate. Also F_Jψ→ψ in norm. By closedness of the actual minimal T this proves ψ∈Dom T and Tψ=T*ψ. There is no N or N² moment hypothesis on ψ. Conversely T⊂T* always. Therefore **on true regular-supported vectors, including arbitrary Hilbert-norm tails, the original minimal and maximal signed primitive domains coincide and their actions agree**. This is not essential self-adjointness on the full Hilbert space, because a maximal-domain vector can have unbounded collapsed tails.

Exactly the same reasoning for a finite signed nonsymmetric scalar word C_v,0 uses its genuine maximal realization (C_v,0^†)* with the finite-word formal adjoint. Identity (1) remains true with the corresponding paired formal adjoint tests and minimal closure. Hence this genuine maximal versus minimal domain coincidence in regular support also holds for the original nonsymmetric scalar words and their formal adjoints. For the symmetric signed primitive a slightly broader sufficient condition is that along some common diverging cutoff sequence J_k,

    J_k^9 ||1_[J_k−r,2J_k+r](N') (I−R)ψ|| →0,                       (2)

with r large enough to cover the finite collection of words at the chosen graph. Then the regular part of the boundary norm still vanishes and (1) closes the actual minimal domain for the whole ψ. In particular a high enough collapsed-tail spin moment ensures (2), but full spin regularization of ψ is unnecessary. This is a genuine partial characterization of where an unresolved scalar signed-domain boundary can live: it requires nontrivial collapsed high-spin tails not controlled by these explicit slow-cutoff commutator budgets. It does not establish necessity of this power or conclude that states failing (2) lie outside the minimal domain.

## Actual exact joint physical kernel equality on this regular class

Let M_CD be the genuine positive combined scalar/vector master of the actual closed words. Its exact zero sector is the intersection of the true closed scalar and vector kernels. If ψ is any vector of that sector, then for every finite Gauss test φ,

    〈ψ,T_G,v,0 φ〉=〈C_v ψ,C_v,0 φ〉=0,
    〈ψ,T_B,v,0 φ〉=〈C_v ψ,C_v,0 φ〉−Σ_a〈D_a,v ψ,D_a,v,0 φ〉/4=0.

The adjoint pairing is exact because φ and its original shifted outputs belong to all finite formal adjoint domains, and ψ belongs to the actual closed constituent kernels. Hence ψ is in the genuine maximal signed primitive domains and all corresponding T_G/B,v*ψ vanish. If ψ has genuine regular spectral support R or satisfies the explicit collapsed boundary condition (2), the foregoing cutoff proof gives membership in all actual selected MINIMAL signed primitive domains and actual T_G/B,v ψ=0. Positive spectral calculus then gives genuine local positive roots h_G/B,vψ=0 and the two true positive form-sum physical Hamiltonians both annihilate ψ. Thus

    (ker M_CD) ∩ Ran R ⊂ (ker H_G ∩ ker H_B) ∩ Ran R.

The reverse inclusion already proved in the exact vector operator closure note holds without any regularity restriction, so we have the equality

    (ker H_G ∩ ker H_B) ∩ Ran R = (ker M_CD) ∩ Ran R.

The analogous equality holds when intersecting the sectors with the slightly more general class satisfying (2). This is a statement on vectors actually supported in the shapes/spin sector or controlled collapsed tails; it is not the stronger claim that the two different exact kernel orthogonal projections commute with R or agree when compressed to R. A vector with merely nonzero regular weight but uncontrolled remaining tail need not satisfy the assumptions. Nor does the equality supply a nonzero exact regular vacuum state: existence and full anomaly dynamics remain separate. What has been closed here is precisely the previously missing reverse kernel implication for all genuinely regular spectral-supported states, with no independent moment assumptions, using the full original Lorentzian scalar linear primitive order and genuine finite-band slow-cutoff commutator rather than stipulating an arbitrary self-adjoint extension.

**Proof scope:** Lean checks the regular/collapsed cutoff scaling and graph convergence budget, and the signed kernel subtraction algebra. The actual regular-shell whole-output commutator estimates, finite adjoint cutoff identity, genuine minimal/maximal domain equality and exact positive physical-clock/combined-master kernel equivalence are the analytic proof above.
