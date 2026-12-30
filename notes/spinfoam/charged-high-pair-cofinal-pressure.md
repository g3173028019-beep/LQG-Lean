[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite shifts of the actual high matching colours: charged line symbol and a compact pressure family

The previous limiting normalized operator kept the twelve distinguished exterior spins exactly equal to their equatorial reference values. Now retain *all off-diagonal transitions* between any fixed finite range of their actual source and target offsets. At one physical flag the large triangle is no longer equilateral in spin: its labels are h (AB), u=h+σ (AC), v=h+τ (BC), where σ,τ may differ. At all twelve matching sides these are genuine external colours, shared at the two true flags. For every fixed offset budget D this enlarged physical cofinal operator exists and is compact; its full mixed low-colour/radial tail obeys C_δ(1+D)^24 Q^(-1/7+δ). The result concerns the limiting operator: no upper uniform in growing D is claimed.

## 1. Exact finite rectangle: spin-weighted compact symbol, normalization and resolution

At one high-pair coupling take arbitrary j_1,j_2, d=|j_1−j_2|, H=j_1+j_2, s=d,d+1,...,H. The physical rank-s intertwiner between the two high slots is a rectangular irreducible tensor, with the familiar singlet factor 1/sqrt(2s+1) coupling to the low pair. Resolve the compact coherent magnetic vector with the true dual on one high slot. At the north ray the two extreme weights are +j_1 and −j_2, so the only surviving high coupled component has q=j_1−j_2, **not necessarily zero**. The extremal SU₂ Clebsch coefficient squared from the single surviving factorial term is

    |<j_1,j_1;j_2,−j_2 | s,q>|²
         = (2s+1) (2j_1)! (2j_2)! / [(H−s)!(H+s+1)!].

For example at s=d this gives the correct normalized unequal-spin minimum-weight coupling, not a substituted rank-zero singlet. Equivalently the single factorial term follows by Schwinger realization: contract H−s singlets and symmetrize the remaining 2s spinor slots. Normalize the high insertion by sqrt(2max(j_1,j_2)+1) after the physical singlet factor; write b_s for its rankwise north amplitude, choosing the ordinary rank-basis phases consistently. Its exact modulus satisfies

    b_d²=1,   b_(s+1)²/b_s²=(H−s)/(H+s+2).                (1)

All signs can be fixed from the nonnegative maximal-first/minimal-second CG convention, with the remaining singlet and physical dual phases carried by the low vector. Even under a different common convention these are fixed unitary basis phases, not a new degree of freedom. At any rotated ray the symbol on a full low cap vector is a sum of the orthogonal rotated |s,−q> components with coefficients b_s; its op norm as a cap tag to its pair is at most one. At each fixed admissible rank and defect, b_s→1 so the limiting symbol is an isometry onto its allowed magnetic subspace. For unequal spins one must not replace this by an m_total=0 state.

There is also a finite, dimension-free cap-symbol error useful for growing ranks. From (1),

    0 ≤ 1−b_s² ≤ [s(s+1)−d(d+1)]/(H+d+2).

Indeed use 1−∏(1−t_i)≤Σt_i with t_i=(2i+2)/(H+i+2). More sharply, writing the elementary factors in (1) as (1−x_i)/(1+x_i), x_i=(i+1)/(H+1), gives uniformly for s≤H/2

    log b_s² = −[s(s+1)−d(d+1)]/(H+1)
                  + O((s+1)^4/(H+1)^3).

The error follows from the odd logarithm power series remainder bounded by CΣx_i³. Hence all physical ranks ≤o(sqrt H) have uniformly isometric *diagonal coherent symbols*, and when d/sqrt H and s/sqrt H have different nonzero or zero limits of squares the squared attenuation is exp(−lim[s²−d²]/H). This quantitative statement is about the actual compact symbol, not a global rate for the entire finite-J transfer integral.

## 2. Taking the actual fixed-offset high-triangle limit

For clarity here is the extension of the original compact two-Fourier stationary calculation, not an assumption that unequal spins have the equal-spin limit. Orient the high cycle C→A→B→C, assigning at each vertex q=j_out−j_in, so the charges at A,B,C are a permutation with signs of h−u, v−h, u−v and sum to zero. Fix every low and radial spin and all the integer/half-integer offsets while h→∞. In the cyclic CP1 kernel of the three original high wedges, the compact insertion between two unit spinors z,w is (up to the chosen dual convention) proportional to

    <z,w>^(H−s) × a tensor polynomial of degree 2s in z,w.

This factorization follows by viewing the invariant as the contraction of H−s antisymmetric fundamental pairs in Sym^(2j_1)⊗Sym^(2j_2), leaving the 2s symmetric rank-s slots; one spinor is the dual Jz, so the singlet pairing is an ordinary overlap. The residual factors have j-dependent scalar fixed by (1) at aligned spinors: for fixed s,d the polynomial type is independent of h, and its aligned rank-q component is nonzero. Thus all residual coefficient derivatives on unit spinors are bounded at fixed labels and their limits are determined by the charged diagonal symbol above. Local azimuth choices describe the spin-weighted symbol as a section; the cyclic product is frame independent since Σq=0.

For the genuine Lorentz wavefunction at X apply this identity to normalized X†z,X†w. Its principal-series norm phase on the diagonal contributes exp(−iγ q log||X†z||²) in the convention E_X^j∝exp(−iγ j log||X†z||²). Choose a common integer large exponent n_0 no larger than every H−s in the three cells and differing from 2h by O_fixed(1); also remove the same n_0/2 from the two high norm-phase coefficients on every wedge. The remaining overlap powers are NONNEGATIVE bounded integers, avoiding any division by an overlap at its zeros; the remaining norm phases and finite-rank insertions have uniformly bounded derivatives on each fixed compact normal set. The high carrier phase/envelope is exactly the original near-ray kernel at power n_0 with this smooth multiplier. In particular the earlier angular stabilizer integration by parts at A and B is unchanged: differentiating the bounded multiplier only changes fixed-label constants, and these two kernel factors dominate both CP1 displacement variables at scale 1/n_0. The root C kernel requires only its uniform bound. The centered compact Taylor limit and dominated angular tails are therefore the same legitimate two-Fourier calculation as in VacuumTriangleAsymptotic/MatchedReturnSharpPressure; one does not assert such derivative estimates uniform in a growing s.

The residual multiplier in the rescaled Fourier variable is its equal-ray value at each physical normal. In the chart H=XX† with a=<z,Hz>, b=<z,H w_perp>/a the oscillatory Fourier factor is exp i(Im(tb)+γ Re(tb)), just as for precisely equal high legs. Two Fourier inversions at the fixed root force both transverse impact coordinates b_A=b_B=0. On that true geodesic choose the positive boost frame X; X†z=exp(t/2)z and log||X†z||²=t, so the normalized spinor direction is unchanged. The resulting local coefficient is precisely the low-geodesic tensor with charged compact low pair symbols |s,−q_v> and the actual unit factors exp(−iγ q_A t), exp(−iγ q_B s) on its two true line integrals. A reversal takes the requisite conjugates. The common normalization is unchanged: n_0/(2h)→1, all three coherent kernel dimensions divided by 2h→1, and the three extracted high normalizing factors use max(j_1,j_2)∼h. The two transverse Jacobians give the same c_γ=16π²/(1+γ²)^2. The true C angular section participates in the same product; it is not averaged separately.

For arbitrary fixed low and complete radial lists, restore the noncompact normal integrals with the real rectangular two-triangle cell majorants in UnpinnedSubpowerOriginalPressure. For each fixed finite exterior low cutoff that theorem's true max-radial tail is uniform in h and decays K^-45 at large K. Thus the charged coefficients, with *all* radial assignments, are the actual pointwise limits of the original scaled matrix in the stable physical tag bases. The charged formula is not a separately proposed kernel. Admissibility including half-integral parities is imposed throughout; no convergence of nonexistent ranks is needed.

## 3. All-scale compactness at every fixed defect budget

In the limiting charge-q symbol the source is Σ_p |j,p;k,−q−p>⊗w_p with orthogonal weights summing to the true tag norm. Along the actual boost the modulus-one longitudinal phase only multiplies the stationary two-time correlation by a unit character; no absolute estimate is degraded. If j≥k, then |p|≤k+|q|. The full-carrier magnetic affinity calculation in AxialPairComparablePressure therefore gives the same weighted physical line map with an additional fixed factor:

    ||F^q_(j,k)|| ≤ C_ε (d_jd_k)^(-1/2+ε)
             (1+|q|)^(1/4)(1+|j−k|)^(-1/4).

In fact the last two factors can first be replaced by [1+(|j−k|−|q|)_+]^(-1/4); we used the displayed separable upper for summation. The adjoint, all spectator slots and the real rank-restricted C pair isometry have the same bounds. For each complete pair of matched offset lists, all previous parity/stack/forest estimates now apply on the actual low indices: there is still one true C isometry and the original D/E compact intertwiners. The 24 source and 24 target line constants cost at most C(1+D)^12 over the genuine graph if all physical offsets are ≤D. There are O((1+D)^12) possible offset lists at each end (including doubled-spin parity only reduces this). The norm of the block matrix across these additional lists therefore costs at most a further O((1+D)^12), not a power of h. For every fixed D and δ>0, on the true enlarged low carrier,

    sum of box norms at largest low/radial bin ≥Q
          ≤ C_δ (1+D)^24 Q^(-1/7+δ).

In particular the whole enlarged cofinal operator T_D is compact and bounded with 0<p_0≤||T_D||<∞. Its finite kernels include actual cross-offset entries, not a direct-sum superselection assumption. The true finite compressions are consistent as D increases; one does not conclude uniform boundedness or coefficient convergence in the unrestricted D→∞ family from this polynomial cost. Also the full finite-J macroscopic transfer remains a distinct problem. The earlier subpower finite-J exponent upper holds without prescribing D because low cap Gauss forces |σ|≤2L, but has no sharp coefficient.

## Verification scope

ChargedHighPairCofinalPressure.lean verifies the exact cleared SU₂ attenuation-product recurrence and its first deficit ledger, the actual charged magnetic edge and high-cycle closure. The compact stationary two-Fourier extension and the infinite-dimensional norm inequalities are explicit analytical deductions above, not certified as integral theorems in Lean.
