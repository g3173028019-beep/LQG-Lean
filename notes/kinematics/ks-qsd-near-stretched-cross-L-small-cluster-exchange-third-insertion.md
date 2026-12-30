[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True near-stretched multiple-spinor zero cluster: cross-L reduction, exact equal-color zeros, and third insertion bound

The equal-small-color ordinary path's exact horizontal cancellation gives ||E||=||T·G||≤C j d. Its sharper horizontal estimate yields more than the previous whole-matrix zero-cluster upper bound: the perturbation that actually mixes distinct old zero branches has only cross-L size O(√j d^(3/2)). By treating the larger L-preserving term exactly first, one obtains a genuinely smaller low spectrum and a uniform THIRD temporary volume insertion estimate. At exact equal small colors, an independent genuine exchange-index argument forces ALL the actual low eigenvalues to vanish identically, including multiple temporary open-spin sectors. These are real finite representation statements for the original equal-color balancing path; not an assumption of a regularized AL volume.

## Actual inter-L wings are weaker than the full E correction

In the near-stretched chart and notation of KSQSDEqualSmallColorNested, the exact horizontal estimates are ||T_±||≤C√j d^(3/2) on each actual first-three highest carrier, while ||T_z||≤C j d. The large longitudinal piece does not control the transition between distinct L. For a true rank-one angular vector T, its stacked transition norm squared to L−1 is the rotation-scalar operator ∑_a T_a* P_(L−1) T_a on the L representation, where P_(L−1) is the genuine first-three total-spin projector. On a highest vector of spin L only the lowering spherical component can land in spin L−1: the other components have magnetic numbers L or L+1, outside that actual representation. Thus the norm there is bounded by the displayed T_− estimate (with the fixed spherical normalization). Rotation scalarity gives the same bound on the whole magnetic L representation and its genuine multiplicity space. The reverse L−1 to L bound follows by adjoints of Cartesian components. Rank one excludes any farther L jumps.

Decompose E=E_parallel+E_cross into its actual L-diagonal and cross-L blocks. The total bounded-spin G generator preserves L. Consequently

    ||E_parallel||≤C_g j d,
    ||E_cross||≤C_g √j d^(3/2),

using the bounded number of allowed L labels for fixed actual g. This is distinct from substituting a diagonal magnetic volume; all off-diagonal entries remain in E_cross.

Put A'=4q012+E_parallel, retaining the entire large L-preserving correction. In the conventional real coupled basis, E and q012 are imaginary antisymmetric Hermitian matrices; the real L-block projections retain this property for A'. For each L with even D_L, the old q012 had exactly ONE zero and all other absolute eigenvalues ≥c j². Since ||E_parallel||=O(jd)=o(j²), the perturbed block has exactly one isolated small eigenvalue; its exact signed spectral symmetry forces that eigenvalue to remain zero. For odd D_L it has no low eigenvalue. The new genuine reference A' thus has exactly one zero in each allowed even defect block and a high gap Δ'≥c'j². Let P' be its zero projection. Since E_cross only connects neighboring L labels and distinct even defects differ by at least two, P'E_cross P'=0 exactly. The zero block of the COMPLETE Q=A'+E_cross now admits the same earlier Schur compression argument with the SMALLER perturbation.

Its actual signed low spectrum therefore obeys

    |λ_low|≤C ||E_cross||²/Δ'
           ≤C d³/j,

and its true low dimensionless fractional volume norm is at most C d^(3/2)/√j. The effective Schur matrix relative to the new exact L-block zeros has that signed scale; its compression remainder O(||E_cross||³/Δ'^2)=O(d^(9/2)/j^(5/2)) is relatively O((d/j)^(3/2)). This includes potential genuine paired small nonzero eigenvalues, but at fixed defect all their dimensionless fractional volumes now tend to zero. The estimate is uniform for d=o(j); the chosen high gap persists since d³/j=o(j²).

## Exact true low zeros whenever the three current small colors coincide

If k0=k1=k2=k exactly on the actual current combined-ray tuple, a transposition S swapping two of the three equal-spin rays is a genuine unitary involution on their tensor carrier, commutes with the collective SU2, and reverses the sign of the original full alternating surrounding signed cubic Q. Indeed the true q012−q013+q023−q123 transforms with the permutation sign under swapping any of the first three. This uses the actual alternating tangential signs of the surrounding source; it is not a general statement for other sign geometries or unequal ray colors.

For a given allowed first-three defect D in the unsaturated upper occupation regime D<2k, use the actual degree-D highest magnetic candidate sector. Its normalized basis consists of all occupation triples n0+n1+n2=D. The trace of S on it is the number of triples fixed by the exchange, namely floor(D/2)+1. The true collective raising map from this sector onto degree D−1 is surjective (by ordinary SU2 raising) and is equivariant for S. Its true highest kernel therefore has trace

    (floor(D/2)+1)−(floor((D−1)/2)+1)
      = 1 if D even, 0 if D odd,

with the D=0 target empty and trace one. This is an exact highest-kernel computation, not an asymptotic oscillator identification. Coupling the first-three total L to the fourth ray for given total open g adds multiplicity one; hence the total true multiplicity-space trace of S is r, the number of allowed even D. The common magnetic 2g+1 copy can be suppressed throughout.

Q anticommutes with S, so in the swap-even/odd splitting it is purely off-diagonal. Rank-nullity gives dim ker Q≥dim even−dim odd=r. On the other hand the true small spectral cluster of Q has dimension exactly r by the established perturbation gap and continuity, since its old A (or new A') had precisely that zero multiplicity. Thus the COMPLETE actual low cluster at exact equal k is identically ZERO. This holds in particular for larger bounded temporary open spins and any fixed or sublinear allowed defect interval. Equal small colors can reappear after genuine balanced rounds of shifts; a single temporary spinor may break that equality, so for the general nested word one must use the quantitative d^(3/2)/√j bound, not impose the exchange-zero result on unrelated shifted tuples.

## True third volume insertion difference

On a common genuine magnetic tensor carrier with three bounded actual auxiliary spinor insertions, all shifted temporary sectors obey the just-proved low bound. The exact cubic finite-difference operators of orders one, two and three obey respectively O(j^(3/2)√d), O(j), O(1). The first two were derived earlier; the third follows immediately by expanding each true signed alternating triple on distinct rays: every surviving third mixed term contains one shift from each auxiliary spinor and no old generator. If their assignments do not hit three distinct rays the term vanishes.

Scale by j², and write the genuine cube interpolation polynomial Q(t1,t2,t3)/j² from these exact signed cubic corner differences (the interpolation is only used for smooth functional calculus, not as a physical cubature). Its first, second mixed, and third mixed derivative norms are O(√(d/j)), O(1/j), O(1/j²), uniformly for 0≤t_i≤1. For the same smooth f that agrees with sqrt|x| on high spectra and vanishes on the low cluster, its first THREE uniform operator derivatives are bounded by the already established Fourier integral with |t|^r weights, r=1,2,3. Chain rule on the cube and integration show that the high dimensionless fractional-volume third difference is bounded by

    C j[(d/j)^(3/2)+√(d/j)/j+1/j²]
      ≤ C d^(3/2)/√j.

The low-volume piece on each of the eight actual vertices has norm at most that same scale by the cross-L analysis, and therefore so does the full true third difference. In particular

    ||Δ³ v||≤ C d^(3/2)/√j.

For the genuine fixed non-erasing fresh-arc assignment, the actual rectangular scalar holonomy multi-commutators through the corresponding common refinement are contractions of these same auxiliary-volume differences; the scalar coefficients are pointwise multiplication factors. The argument for two spinors extends to three by applying the exact generator product rule one more time; the original angular indices, true shifted irreducible blocks and low spectra are kept. No assumption of independently commuting SU2 matrix holonomies is made.

## A further controlled true Lorentzian commutator

For the actual dimensionless ordinary e=∑F[v,X]G, with the same genuine fixed-regulator caveat as in KSQSDEqualSmallColorNested, scalar outer Y,Z multipliers commute with F,G. It follows from the true third-volume bound that ||[[e,Y],Z]||≤C d^(3/2)/√j, whereas the single outer commutator had O(d). For the true inner k=[v,e], apply Jacobi twice:

    [[k,Y],Z]=[v,[[e,Y],Z]]
        +[[v,Z],[e,Y]]+[[v,Y],[e,Z]]+[[[v,Y],Z],e].

With the established actual local block norms this gives ||[[k,Y],Z]||≤C √j d². In particular the additional genuine scalar holonomy commutator of the real exterior two-K-factor and one-volume-factor Lorentzian word has bound

    ||[t,Y]||≤C[(√j d²)(j d^(3/2))√(j d)
                   +(j d^(3/2))² d]
             ≤C j² d⁴.

Restoring units, ||[H_T,Y]||≤C√eta j² d⁴. At fixed d and ell, the true normalized fast Lorentzian matrix H_T/(ell j²) has local commutator with a genuine fixed auxiliary holonomy of order j^(-1/2), on the stated real non-erasing charts. This is actual angular regularity of the large T term, not its vanishing. It gives precisely stronger local commutator information for future resonance/current estimates; a physical long-time holonomy-conservation claim would require actual graph-depth guards and the true positive-root evolution, which have not been demonstrated.

Lean checks the exact occupation/exchange trace arithmetic, parity separation, rank-count inequality and full twice-nested Jacobi identity. All SU2 transition norms, exchange action on the actual cubic, actual small-cluster and multiple volume insertion estimates and physical ordinary commutator estimates are analytic as above.

