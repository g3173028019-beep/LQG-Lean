[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A positive physical rigging from sharp spectral windows of the actual constraint

This is a sector construction for the original orientation-even full-difference negative-exponential LQC constraint [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893), [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190). It works both with the [shallow dilation packets](lqc-negative-exponential-shallow-global-dilation-modes.md) for 0<a<c (including the illustrated λ_s=1) and with the [steep null packets](lqc-negative-exponential-steep-null-abel-response.md) for a>c. The critical a=c is not inferred by continuity here. A previous lower bound left it possible that the unmatched density diverged. We now get uniform **two-sided** bounds and use the actual spectral projections to build a nontrivial positive rigging on a dense invariant test domain. Uniqueness of the limiting form across resolutions is not assumed.

## A uniformly finite positive zero response

In either established construction let U_j,V_j be the real true full zero solutions with W(U_i,V_j)=δ_ij, internal Wronskians zero. Let A_U and A_V be corresponding self-adjoint realizations containing ζU_j or ζV_j for a common fixed scalar cutoff to the right endpoint. The genuine source k_j=S*(ζV_j) is supported on the finite scalar transition slab. For a finite set J and k=Σ b_j k_j, write V=Σ b_j V_j. The lower test already proves D_U(ε;k)≥c_J||b||², where D_A=(ε/π)||(A−iε)^−1 k||². In the matched domain k=A_VζV and D_V(ε;k)∼(ε/π)||ζV||².

There is a complementary uniform upper bound for the *very same source*, in **every** self-adjoint realization A of the minimal constraint. Let χ_T transition in the far past [−2T,−T], from zero to one, and set w=(ζ−χ_T)V. This is compactly supported in scalar time and belongs to the minimal domain: first approximate the true finite-energy solution on its bounded scalar support by smooth higher-volume data, using bounds for the function and its cutoff source; then truncate the superpolynomial volume tails and mollify on this fixed scalar interval. Thus A w=k−r_T independent of extension, with r_T=−χ_T''V−2χ_T'V'. In the steep case the proved past norm and derivative bounds give ||w||≤C_J√T||b|| and ||r_T||≤C_J||b||/√T. In the shallow case they give ||w||≤C_J T||b|| and ||r_T||≤C_J||b||/T. Since A is self-adjoint,

    ||(A−iε)^−1k|| ≤ 2||w||+ε^−1||r_T||.

Choose T=ε^−1 in the steep case and T=ε^−1/2 in the shallow. In either case D_A(ε;k)≤C'_J||b||² at all sufficiently small ε. Thus the unmatched original positive Abel density stays **bounded above and away from zero**, while the matched one goes to zero. The proof would fail for an arbitrary formal nonintegrable solution with no true compact-slab source or no past norm control.

## Sharp, positive energy measurement with no Lorentzian smoothing

Writing μ_k^A for the actual positive spectral measure, one obtains for small r>0

    c_J r||b||² ≤ μ_k^U([−r,r]) ≤ C_J r||b||²,               (1)
    μ_k^V([−r,r])=o(r²) for fixed b.                          (2)

For the upper bound the Poisson kernel in D_A(r;k) is ≥1/(2πr) on [−r,r]; this bound in fact holds for every completion A. To see the lower bound, choose ε=r/L with a fixed sufficiently large L. Outside the sharp interval the Poisson contribution is O(ε/r)||b||²: decompose r<|E| up to a fixed small radius into doubled annuli, use the established upper linear mass at each outer radius, and sum Σ2^−j. The tail beyond the fixed radius is O(ε)||k||², with ||k||²≤C_J||b||². For large enough L the tail costs less than half the positive lower D_U. Since the kernel inside the window is at most 1/(πε), its mass must be ≥c'_J ε||b||². The fixed L is absorbed into (1). Finally k=A_VζV means μ_k^V=E² μ_{ζV}^V; (2) follows from the absence of zero point spectrum for every extension. The exact local spectral scaling exponent in (1) is one; this does not by itself say that the spectral measure has a continuous density near zero.

## Dense invariant test space and a real positive rigging

Choose A=A_U. For sharp physical-value windows set Q_r(f,g)=(2r)^−1(f,1_[−r,r](A)g). For the countable actual prepares k_j every finite Gram matrix Q_r(k_i,k_j) is uniformly bounded; its smallest eigenvalue on each fixed finite family stays bounded below by (1). From any resolution sequence tending to zero extract one common diagonal subsequence on which all these matrix entries converge. Their limits form a strictly positive Gram form on the finite span for every such subsequence, not just a nonzero scalar normalization. For any v∈Dom A,

    Q_r(A v,A v) ≤ (r/2)||v||² →0;

all mixed tests involving a constraint range vector then vanish by Cauchy–Schwarz against any bounded-Q_r preparation. Thus on the dense test space ran A+span{k_j} this subsequence defines a positive semidefinite limit whose radical is precisely ran A. Density holds since the auxiliary zero kernel is trivial. This statement already uses the common compact-scalar preparations **without changing them**.

For a conventionally smooth invariant refined-algebraic-quantization test domain, put D∞=∩_{m≥1}Dom A^m and k̃_j=e^(−A²)k_j. Then

    Φ=A D∞ + span{k̃_j} ⊂ D∞,       AΦ⊂Φ.

The space A D∞ is dense, by cutting spectral vectors away from zero and infinity. Each k_j−k̃_j lies in ran A because (1−e^(−E²))/E extends boundedly through zero and the resulting vector is in Dom A. Consequently replacing the preparations by the smooth copies gives the **same** physical Gram limits; in particular Φ has a countably infinite-dimensional positive physical quotient. The constraint group preserves Φ and every physical class: for k̃_j use the bounded multiplier (exp(isE)−1)/E and smoothness, and for A D∞ use spectral calculus. The limit has Q(Aφ,ψ)=0 and the usual adjoint/intertwining property for bounded observables commuting with the constraint spectral measure whenever the observable and its adjoint preserve Φ, since each finite-r form has that property already.

Completion is a positive separable Hilbert space of actual zero preparations, not a point eigenspace. The proof does not show all subsequential Gram matrices coincide or identify this energy-window norm with the separately constructed [incoming-flux norm on standing solutions](lqc-shallow-positive-log-clock-hilbert.md). It establishes existence, positivity, nondegeneracy on all these independent sources and constraint invariance; no preferred extension, absolute continuity in a neighborhood, or completeness over all preparations is assumed.

Lean leaf `LQG.Phenomenology.LQCExponentialSharpZeroRigging` verifies the common minimal-domain residual, balance of upper estimates, central-window kernel and exact dyadic-tail algebra, as well as zero-class-preserving smoothing and group invariance. Unbounded functional calculus, sharp spectral estimates and diagonal construction are analytic.
