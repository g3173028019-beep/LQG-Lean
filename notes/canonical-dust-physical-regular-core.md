[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual original positive local roots and true physical Gaussian/Brown form sums inherit a globally bounded regular-collar commutator; true common finite-test graph approximation on regular-supported physical states

The previous regular spectral collar G made exact simultaneous finite-spin approximation possible in the original local positive-root graph norms, by bounded commutators with their true closed signed primitives and Hilbert-scale interpolation. These commutators also transfer to the actual positive fourth roots themselves, WITHOUT any self-adjointness assumption on the signed scalar/Brown primitive. The genuine physical Hamiltonians are the closed positive form sums of those local roots. A direct form argument then gives bounded commutators and graph-domain invariance of this regular localization for the true whole physical sums. Consequently the same actual finite-spin cutoffs converge in the physical H_G and H_B graph domains on regular-supported states (and in their joint first-energy form domains when those alone are known). This is a real global operator-domain result about the given local-root ordering and actual original form realizations, not a new Hamiltonian or a claim of dynamical preservation of all regular states.

## Actual doubled primitive and bounded local-root commutators

Fix the original finite graph and fixed physical ħ, β, Λ=0. For any actual closed symmetric signed local primitive T (Gaussian or Brown) on the original Gauss Hilbert space, use the canonical self-adjoint doubled operator

    A = [[0,T*],[T,0]],     Dom A=Dom T ⊕ Dom T*.

It is self-adjoint for ANY densely defined closed T (the off-diagonal adjoint pair with these actual domains), including the original possibly non-selfadjoint minimum signed realization. Its actual positive square is diag(T* T, T T*), so \(|A|^{1/2}=\mathrm{diag}(h,\widehat h)\) with the true original local positive Hamiltonian h=(T* T)^(1/4) in the first component. No identification of the second component with the original physical Hamiltonian is made. This doubling construction is a functional-calculus argument, not an additional physical sector included in the true dynamics.

Let G be the genuine bounded self-adjoint smooth dyadic regular spectral collar equal to identity on the exact regular projection R constructed in the preceding note, and A_J=G F_J the commuting self-adjoint bounded finite-rank cutoffs. We write X for G or any A_J. That note proved that X maps Dom T into itself and 

    T X−X T=K_T(X)

extends to a bounded operator, uniformly for A_J, with K_T(A_J)→K_T(G) strongly. Their adjoints also converge strongly: on D the commutators are skew-adjoint (since both T and the bounded X are symmetric, with X mapping D into D), and hence the bounded extension satisfies K_T(X)^* = −K_T(X) exactly. Even without this symmetry the adjoint commutator can be handled by the finite-band support estimates. A direct adjoint test gives X maps Dom T* into itself and T*X−XT*=−K_T(X)^*. Consequently \widehat X=\mathrm{diag}(X,X) preserves Dom A, and [A,\widehat X] is globally bounded with entries the two true primitive commutators. The corresponding doubled bounded commutators for A_J converge strongly to those of G, uniformly bounded. This uses the true actual closed T and its genuine adjoint, so no mistaken replacement by F=C* C or a different scalar extension is involved.

For any self-adjoint A (possibly unbounded) and bounded self-adjoint X̂ preserving its domain with bounded [A,X̂], the genuine half-Hölder commutator bound from the earlier vector-volume proof applies without a finite dimensional restriction. In fact the resolvent identity gives for F_t(A)=A²/(A²+t²)

    ||[F_t(A),X̂]|| ≤ min(2||X̂||, ||[A,X̂]||/t).

Integrating against c t^(−1/2) using the scalar spectral representation of |A|^(1/2) yields a norm-convergent bounded commutator operator with norm at most C sqrt(||X̂|| ||[A,X̂]||). To identify it with the actual unbounded graph commutator, first use truncated integrals on Dom A; X̂ maps that domain by assumption. The spectral theorem gives convergence of the integrals to |A|^(1/2) on that domain. The bounded commutator limit extends to all Dom |A|^(1/2) by graph-core spectral truncation of A (or via interpolation); this also proves X̂ preserves that domain. Strong convergence of the resulting bounded half-power commutators for X̂_J→Ĝ follows by dominated strong integration: at each t use the resolvent identity and strong convergence of the bounded primitive commutators, and dominate by the common integrable min bounds. Restricting to the first doubled component gives for the genuine original local h

    [h,X] bounded,   ||[h,X]||≤C sqrt(||X|| ||K_T(X)||),
    [h,A_J]→[h,G] strongly, uniformly bounded.

The same X=G and sequence A_J work for every actual local Gaussian and Brown root (finite number at fixed graph). This derives an actual physical-positive-root operator result without proving the nested signed scalar itself essentially self-adjoint on degenerate sectors, without demanding a nonzero root symbol, and without imposing a common fractional form core.

## Transfer to the true original physical positive form sums

Let H denote either actual H_G or H_B with represented closed nonnegative form q_H(u)=Σ_v||h_v^(1/2)u||² on the intersection of the true individual form domains. For each true local positive self-adjoint h_v, the bounded [h_v,X] implies X maps Dom h_v into itself with bounded graph-space norm; Hilbert interpolation gives preservation of Dom h_v^(1/2). Thus X preserves the actual full form-domain intersection. On a single local root form one has the genuine polarized identity

    q_v(w,Xu)−q_v(Xw,u)=〈w,[h_v,X]u〉

for w,u∈Dom h_v^(1/2). Prove first on Dom h_v by the operator identity and then approximate in its INDIVIDUAL true form norm using the bounded graph/form action of X. No simultaneous common finite test approximation is required for this extension; once the identity is valid for each local root individually it can simply be added on the full intersection. This yields

    q_H(w,Xu)−q_H(Xw,u)=〈w,K_H(X)u〉,
    K_H(X)=Σ_v[h_v,X] bounded.

If u∈Dom H, then the left second term equals 〈Xw,Hu〉 and the right is bounded in the Hilbert norm of w. The representation theorem therefore gives Xu∈Dom H and the actual operator identity

    H Xu = X Hu + K_H(X)u.

This establishes genuine global graph-domain compatibility of the actual regular collar with the FULL original positive physical Hamiltonian. For the finite rank A_J the commutator K_H(A_J) is uniformly bounded and converges strongly to K_H(G) by the finite sum of the local strong convergence just proved. As A_J→G strongly, the identity yields

    A_J u→Gu and H A_J u→HGu  for every u∈Dom H,

with uniform graph-operator bound for the approximations. Hilbert-scale interpolation of the genuine nonnegative self-adjoint H then gives the same strong convergence in its actual first-energy form norm on Dom H^(1/2). Indeed uniform endpoint Hilbert/graph bounds give uniform intermediate form bounds, and Dom H is dense in its true form space by its own spectral theorem. For any actual ψ supported in R, Gψ=ψ and A_Jψ=F_Jψ. Hence the exact common finite-spin sequence F_Jψ approximates ψ in BOTH original H_G and H_B graph norms whenever ψ lies in the two actual domains; if ψ only lies in their common first physical energy form domain, it approximates simultaneously in those form norms. No support-commutation of H with R, no whole unrestricted common core statement, and no insertion of G into the true Hamiltonian is asserted. The exact physical energies of these configurations can thus be approximated in their genuine domain by actual finite test states without the previously unresolved common-root-form domain concern, provided precisely this genuine regular-support condition holds.

## Actual Heisenberg regular-collar detector and conditional direct physical compression comparison

Since G is bounded and now has globally bounded genuine [H,G], the exact true unitary U_H(t)=exp(−itH/ħ) gives on the full Hilbert space

    U_H(t)* G U_H(t)−G = (i/ħ) ∫₀^t U_H(s)* K_H(G) U_H(s) ds,
    ||U_H(t)* G U_H(t)−G|| ≤ |t| ||K_H(G)||/ħ .

This follows first by differentiating on Dom H and then bounded extension. G is a true positive smooth regular geometry detector, not an exactly sharp support projection, and its expectation in every pure/mixed state therefore varies by at most the indicated amount. This is an actual unmodified physical-time observable bound at fixed graph/ħ, not a proof that regular states stay regular. Constants may depend on graph, chosen collar and physical action; no uniform continuum leakage rate is established. Analogous true finite-rank collar detector commutator convergence is available from K_H(A_J)→K_H(G) even though the physical fourth root need not preserve finite spin bandwidth.

As a precise conditional application to the original physical time unitary comparison, suppose a genuinely chosen exact original orbit u(t)=U_H(t)u₀ belongs to Dom H and satisfies G u(t)=u(t) throughout a fixed real interval [0,T] (for example support in R throughout; the verification of such preservation is a separate dynamical condition). Since u(t) is differentiable, G H u(t)=H u(t) too. The graph-norm compact curve u(t), uniform graph bounds and strong convergence A_J→G give uniform graph approximation A_Ju(t)→u(t). These approximants lie in the finite spin input cap P_(2J) of the true F_J, with H A_Ju(t) approximating actual H u(t) in norm. Define only for comparison the bounded true physical compression H_J=P_(2J) H P_(2J) (original root/action first, then compression), not a different root of truncated primitives. The genuine derivative of the approximant is iħ d(A_Ju)/dt=A_J H u. Its discrepancy from the bounded comparison generator H_J A_Ju is bounded by the two uniform limits A_J H u→H u and P_(2J)H A_Ju→H u, and hence tends to zero uniformly. Actual comparison Duhamel implies U_(H_J)(t)A_Ju₀→U_H(t)u₀ in norm on this full fixed interval under the stated domain/support condition. This is a direct finite spin approximation of the actual positive Hamiltonian along a genuinely regular-supported exact trajectory, without the earlier auxiliary Yosida order; critically the orbit regular support is still an input that requires independent physical proof. For arbitrary actual original states outside regular support the prior ordered resolvent and unmonitored spin-tail criteria remain the valid general approach. None of this shows full scalar self-adjointness or fixed-Planck unfiltered continuum GR on the entire Hilbert space.

**Proof scope:** Lean verifies the positive scaling and norm-budget algebra. The true doubled closed-operator resolvent commutator, individual root form extension, actual physical sum representation theorem, graph/form convergence, Heisenberg and conditional full physical compression comparison are the analytical proof above.
