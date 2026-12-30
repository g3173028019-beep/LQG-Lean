[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Every calibrated physical state has an actual two-sided spectral packet with its original scalar/volume waveform

The all-channel inverse does more than read coefficients. Its adjoint yields original global normalizable, two-sided-energy packets synthesizing the genuine on-shell scalar field and geometric volume probabilities for **every** physical channel vector, including those with no finite volume moment. It improves the earlier positive-only construction, which used an energy-density inverse, strict target traces and positive energies only. It does not assume a nonzero scalar spectral density exactly at zero.

Keep A=A_U, the normalized finite-clock source map L, X_r=Π_r L, G_r=X_r*X_r, Π_r=1_[−r,r](A), and B_r=r²(G_r+r²I)⁻¹ from the [unknown-profile result](lqc-signed-rigging-unknown-all-volume-profile.md). For any x in the whole number space K define the linear genuine signed packet

    Y_r x = X_r(G_r+r² I)⁻¹ x ∈ Ran Π_r ⊂ Dom A.

For each fixed x, ||A Y_r x||→0 **in absolute auxiliary norm**, without dividing by ||Y_r x||. Indeed

    ||A Y_r x||² ≤ r²||Y_r x||²
       = <x,B_r(I−B_r)x> ≤ <x,B_r x> → 0.

The comparison uses the measured infinite-channel Gram and the proved strong B_r→0; bounded spectral support alone would only have given a relative bound. Also ||Y_r||≤1/(2r), by its singular-value multiplier. The construction is the same linear procedure for all targets; no unknown-state rank parameter or choice of profile regularization is required.

## Identifying what is measured in the original spacetime variables

Fix any scalar cut t₀ and restrict to the **whole future** I=[t₀,∞) in the original scalar measure; finite observation intervals follow as restrictions. The bounded zero-energy solution map P_I sends arbitrary weak right traces (h₊,h₋) to their genuine K-valued original scalar waveform on I. This is the actual scattering map with the full coupled volume links. At the physical energy the source mismatch map on I is

    b_I F = C P_I* F,         C(h₊,h₋)=L_U h₊+h₋,
    L_U = D_v^{1/2} U D_v^{-1/2},       D_v=dN.

Consequently its adjoint V_I=P_I C* sends x to the genuine full zero-constrained scalar wave with free traces **(L_U* x,x)**. They exactly implement U for strict inputs; for general x∈K this is the continuous weak matching relation, not an illicit D_v^{1/2} applied to a rough state. V_I is bounded; restrictions from different scalar cuts agree. It is bounded below on each nonempty finite observation interval by the previously proved original two-sign observability and ||C*x||≥||x||. Thus every x≠0 is visible somewhere on each such interval.

From the exact [analytic band projection](lqc-entire-band-one-clock-anchor.md), uniformly in F∈L²(I;K),

    ||Π_r(F−L b_I F)|| ≤ C_I r^{5/4} ||F||.

Indeed the zero-order term cancels. The remaining terms are A^k Π_r L times bounded analytic Taylor coefficient maps (k≥1); ||Π_r L||≤C r^{1/4}. Their norms are summable geometrically uniformly because the causal Volterra operator on this fixed half-line is bounded, and b(·) for its sources is bounded analytic on any fixed small circle. No pointwise spectral density for E<0 is used. Pair F with the signed packet. Its zero-order term is <b_I F, (I−B_r)x>. The residual costs at most C_I r^{5/4}||F|| ||Y_r|| ||x||. Taking the supremum over the whole unit ball of original sources yields the **strong local waveform reconstruction**

    ||1_I Y_r x − V_I(I−B_r)x||_{L²(I;K)} ≤ C_I r^{1/4}||x||,
    ||1_I Y_r x − V_I x||_{L²(I;K)} → 0.

Thus this is considerably stronger than fixed-source distributional pairing, norm control of the constraint residual, or an isometry onto abstract multiplicity labels. If x∈Ran |D_v^{-1/2}U*D_v^{-1/2}| the rate in the second line is O_{I,x}(r^{1/4}). The assertion is for each fixed cut; it does not exchange r↓0 with a conditioning window whose norm itself vanishes as the cut moves arbitrarily far. Since the nonzero limiting generalized zero wave is not globally auxiliary normalizable, strong convergence across the entire scalar line is not claimed.

## A positive original relational volume measurement for every such physical state

Take any nonempty bounded scalar observation interval J⊂I, any Borel subset B of J × {physical volumes}, with M_B the *actual* joint multiplication projection in the original clock and volume coordinates. Define H_J=V_J*V_J and H_{J,B}=V_J*M_B V_J on K. Then 0≤H_{J,B}≤H_J and H_J is bounded with bounded inverse by finite clock observability. The genuine auxiliary packet measurement satisfies, for x≠0,

    ||M_B Y_r x||² / ||1_J Y_r x||² → <x,H_{J,B}x>/<x,H_J x>.

In fact convergence is in total variation over all such detector sets B for this J: L² convergence on J controls the L¹ difference in squared pointwise norms by the sum of the norms times their difference, and the common denominator stays nonzero. Thus no regularity or bounded-moment hypothesis is tacitly forced on the observed physical state, nor is an abstract multiplicity label substituted for geometric volume. The normalized POVM is M_J(B)=H_J^{-1/2} H_{J,B} H_J^{-1/2} evaluated in the **conditioned** state H_J^{1/2}x/||H_J^{1/2}x||. In general evaluating it on x/||x|| would divide by the wrong detection probability. As U changes the actual P_J is the same but the matched inputs (L_U* x,x) change. This distinguishes original relational dependence from an assumed universal scalar-time Hamiltonian.

For fixed x≠0 the auxiliary norm of Y_r x grows at least c_{J,x} r^{−1/4}, because its local norm has a nonzero limit while ||1_J Π_r||≤C_J r^{1/4}. Normalizing the global packet leaves the conditional probabilities intact but the probability of landing in the fixed clock interval is O_J(r^{1/2}). There is no normalizable zero eigenvector or claim of cost-free postselection.

Lean 4.37.1 LQCExponentialSignedOnShellSynthesis.lean checks the true Gram-filter absolute residual factor, local source-pair split and conditional normalization identities. Full two-sided spectral calculus, Volterra control, original-clock wave reconstruction and total variation are analytic proofs, not Lean-checked infinite-dimensional analysis.
