[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Unconditional all-time natural output-inverse-volume scalar residual probabilities under the original Gaussian physical Hamiltonian

This is an original quantum constraint/physical evolution statement at fixed graph and physical ħ, with the original HLL Gaussian clock unchanged. Unlike the earlier common near-zero combined master probability estimate (which used norm-stationarity on a restricted time scale), the following weighted **scalar magnitude** measurement is controlled for every proper time, at the actual unfiltered state. It does not assert the same for the unbounded squared master or the Brown vector term.

## The genuine weighted scalar operator and its form order

Fix a vertex, the true scalar C_0 on finite Peter–Weyl invariant tests, its minimal closure C, and the actual positive Gaussian local h_G=(T* T)^(1/4), T=closure(C_0^† C_0). The earlier Gaussian vacuum bridge established the genuine closed form inequality |C|≤h_G without assuming T=C*C. For any fixed bounded output operator B preserving the finite-word adjoint test domain, define Z=closure(B C_0). In particular the original positive volume V on the covariant output has finite-spin blocks and the bounded operators B_ε=(V+ε)^(-1/2), ε>0, preserve these tests. The actual adjoint on finite tests is C_0^† B_ε, densely defined, so Z_ε exists as that specified closure. The argument also holds for B of the form Q B_ε where Q is a genuine bounded output-volume spectral projection commuting with V, and for the difference of two such cutoffs. We use the actual full output Hilbert space, not a projection of the input constraint that might erase higher-spin children.

Every u∈Dom C admits finite tests u_k→u, C_0 u_k→Cu by the definition of C. B is bounded, so u∈Dom Z and Zu=BCu. Hence, for ξ in Dom C, ||Zξ||²≤||B||²||Cξ||². This is an inequality of the actual represented nonnegative closed forms Z*Z≤||B||² C*C, with Dom C included in Dom Z. No converse inclusion is needed. By genuine positive resolvent order and the fractional power integral at exponent 1/2, |Z|=(Z*Z)^(1/2)≤||B|| |C|≤||B|| h_G in closed form order. The proof works even if C is not symmetric and Z has a larger graph domain than C; in particular it does not assume Z and V commute. On finite rational rectangular matrices the same squared bound is exactly the `weightedWordDomination` theorem, with every original output row retained.

For the natural output weight, ||B_ε||≤ε^-1/2. Let H_G be the actual original represented total positive Gaussian form sum. At every physical time τ under U_G(τ)=exp(−iτ H_G/ħ), any initially normalized normal state with finite E=Tr ρ H_G therefore obeys

    Σ_v Tr(ρ_τ |Z_{v,ε}|) ≤ E / √ε,   ρ_τ= U_G(τ) ρ U_G(τ)*.

Each first (nonnegative absolute spectral) moment is well-defined on the actual unmeasured evolved state, even when that state is not in Dom C or Dom Z. This follows from the original positive H_G form conservation and the fractional form order, not from survival of a high-spin packet, a compact geometry domain, or a second unbounded constraint moment. For any δ>0, the true high-spectrum probability of each separate magnitude is bounded by its expectation/δ, hence

    Σ_v Pr_{ρ_τ}(|Z_{v,ε}|>δ) ≤ E / (δ √ε)                 (1)

uniformly for ALL τ. There is no common local commuting spectral measure assumed. For mixed states, the positive trace forms are defined by monotone spectral truncations; all bounds follow componentwise or directly using a purification.

## Cut output volume at a positive physical threshold, and take its regularizer away

One can also compare actual strict inverse-volume scalar measurements that only inspect positive output-volume sectors. Fix a physical number a>0 and Q_a=1_[a,∞)(V). The genuine bounded output strict inverse B_{0,a}=Q_a V^(-1/2) has norm≤a^-1/2; the product is defined to be zero outside the projection. For B_{ε,a}=Q_a (V+ε)^(-1/2), both strict and regularized finite-block weights obey this exact same bound. The derivative of v↦v^-1/2, or the radical identity verified in Lean `inverseRootDifferenceBound`, gives

    ||B_{0,a}−B_{ε,a}|| ≤ ε / (2a^(3/2)).

Indeed with s=√v,r=√(v+ε), 1/s−1/r=ε/[sr(s+r)], and v≥a implies sr(s+r)≥2a^(3/2). Both weighted finite words and their difference are closable as above. In particular, the genuine bounded-output strict word Z_{0,a}=closure(B_{0,a}C_0) and genuine difference word ΔZ_{ε,a}=closure((B_{0,a}−B_{ε,a})C_0) satisfy first magnitude form control

    Σ_v Tr ρ_τ |Z_{0,a,v}| ≤ E / √a,
    Σ_v Tr ρ_τ |ΔZ_{ε,a,v}| ≤ ε E / (2a^(3/2)) .         (2)

These are true spectral tests of the respective closed words. Outside their common strong domains ΔZ is not silently identified with the operator difference. No statement is made that a→0 at fixed state yields a densely defined strict full output inverse under the originally specified ordering: that exact domain issue is recorded separately. Here a may tend to zero along the physical state sequence with explicit control.

## Operational simultaneous successful separate measurements, without assuming commutation

At any chosen τ use the genuine projections P_v=1_[0,δ](|Z_{v,ε}|) in a sequential finite measurement protocol. On a pure normalized u (or a purification of ρ) put u_0=u, u_j=P_j u_{j-1}, Q_j=I−P_j. Its actual probability of any failure is L=1−||u_N||²=Σ_j||Q_j u_{j-1}||² by exact orthogonal norm loss. Let p=Σ_j||Q_j u||², the sum of the individual pre-protocol failure probabilities, bounded by (1). Then

    1−Re⟨u,u_N⟩ = Σ_j Re⟨Q_j u,Q_j u_{j-1}⟩ ≤ sqrt(p L).

Also 1−Re⟨u,u_N⟩≥1−√(1−L)≥L/2. Thus L≤4p (when L=0 immediate; otherwise divide by √L). This derives the finite noncommuting measurement bound directly for the genuine weighted scalar projectors. The same argument works for the finite strict-output or difference-word collection. The statement is about the entire actual measurement protocol on a single freely evolved state, not simultaneous classical values or an extra measurement during its original free evolution.

## Concrete fixed-Planck family with vanishing physical inverse regulator and all-time control

The previously constructed true positive common aggregate band on regular high-spin states (common-low-spectrum proof) gives physical E_G=O(t^(1/24)), t→0, on the *same exact fixed original graph and microscopic Planck* state family. At launch both physical clock energies and both combined master forms are small from that actual positive aggregate. Now choose the independent true natural output scalar measurement regulator ε=t^(1/48) and threshold δ=t^(1/96), with fixed physical unit factors understood. Eq. (1) implies the sum of actual weighted scalar spectral failure probabilities =O(t^(1/48)) and actual sequential failure probability of the full finite set =O(t^(1/48)), uniformly in every real τ, with ε physically tending to zero. This ε need not coincide with the prior aggregate's own positive regularizer; the comparison holds for every ε. Writing q=t^(1/96) gives E=O(q⁴), ε=q², δ=q, and bound O(q²), exactly the rational exponent calculation checked in Lean. For Eq. (2), take output threshold a=t^(1/48) for the genuinely strict bounded output weight; it has the same uniform probability scale. Choosing e.g. ε=t^(1/24) for the difference-word comparison (using a=t^(1/48), δ=t^(1/96)) gives a still smaller failure O(t^(1/24)) since ε E /(a^(3/2)δ)=t^(1/24+1/24−1/32−1/96)=t^(1/24). The initial regular geometry is noncollapsed and macroscopic; no claim of finite-volume tightness at arbitrarily late τ follows solely from this scalar bound. For each fixed proper-time interval at this low fixed-Planck mass, the prior state-norm persistence implies the actual bounded regular geometry probabilities remain controlled as before. Unlike that prior finite-time statement, (1)-(2) do not lose their size on arbitrarily long physical times, because they use the conserved original positive Gaussian energy, not norm proximity to the initial state.

This directly advances the actual physical scalar constraint/weighted-observable interface under unchanged dynamics and genuine bounded measurements, with no redesigned state Hamiltonian. It neither promotes small first spectral moments to small squared weighted master after evolution nor claims analogous all-time Brown or full vector control: the required joint unbounded domains or a genuine stronger timelike operator comparison remain open. Nor is an exact nonzero regular common physical kernel inferred from the high-volume family.

**Proof scope:** Lean target `CubicDustProperScalarPersistence` verifies the rectangular weighted Gram domination, finite expectation/failure sums, actual inverse radical difference comparison, sequential failure algebra and scale. The original operator closures, unbounded fractional order, true Gaussian form conservation, spectral measurements and pure/mixed sequential bound are the analytic proof above.
