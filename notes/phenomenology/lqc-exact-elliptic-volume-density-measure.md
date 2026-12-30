[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact first-site geometric density law, including both soft spectral edges

Consider the physical late scalar measurement of the bounded geometric density ρ=N⁻¹ΘN⁻¹ already obtained for the **original quantum constraint**. Write c²=12πG and choose a volume-preserving phase for an incident e_n, or mix the actual matched sign weights as in [the spectral-law result](lqc-full-late-geometric-density-distribution.md). This gives a closed density rather than a finite-chain approximation or only its variance. Use parameter convention K(m)=∫₀^{π/2}(1−m sin²t)^(−1/2)dt, **not** modulus convention. Set t=E/(4c²). For 0<E<4c²,

    dμ₁/dE = 2/[c²(K(t)²+K(1−t)²)].

For every true n, the density is n p_n(1−2t)² dμ₁/dE, where p₀=0, p₁=1 and

    (2n+1)p_{n+1}(x)=4nx p_n(x)−(2n−1)p_{n−1}(x), n≥1.

Thus arbitrary dephased late preparations have the convex mixture of these explicit positive densities with the actual incident/reflected weights. For general countably supported weights the sum is understood in L¹, by normalization; no pointwise endpoint estimate uniform in n is assumed.

**Derivation retaining the true lower endpoint.** In normalized volumes write ρ=c²(2I−J) with J's off-diagonal entries a_n=(n+1/2)/√(n(n+1)), n≥1. For real z=2x>2 the decaying Jacobi solution is f_n=√n Q_{n−1/2}(x), where Q is the usual, not Olver normalized, order-zero Legendre Q. Substitution in the [degree recurrence](https://dlmf.nist.gov/14.10.E3) proves the row equation. For fixed x=cosh η>1 the decaying solution follows e.g. from the [large-degree expansion](https://dlmf.nist.gov/14.15.E14): Q in this convention is Γ(ν+1) times the Olver Q, hence decays exponentially with degree. The physical first-row defect is a₁f₂−zf₁=−Q_{−1/2}(x)/2; the omitted link to volume zero cannot be replaced by another physical edge. The square-integrable Weyl solution then gives

    m_J(z)=<e₁,(J−z)⁻¹e₁>=−2 Q_{1/2}(z/2)/Q_{−1/2}(z/2).

Analytic continuation from z>2 proves the formula in the upper half-plane (any putative poles there are removable in the ratio by resolvent analyticity). The boundary values are Qν(x+i0)=𝖰ν(x)−iπ𝖯ν(x)/2 on (−1,1) by [the cut formula](https://dlmf.nist.gov/14.23.E2), with the Γ normalization just specified. The real Ferrers solutions obey 𝖯₊𝖰₋−𝖰₊𝖯₋=2 at degrees ±1/2: combine the [derivative recurrence](https://dlmf.nist.gov/14.10.E5) at ν=1/2 and the [Ferrers Wronskian](https://dlmf.nist.gov/14.2.E6). It follows that (Im m_J(2x+i0))/π=2/[𝖰₋²+(π𝖯₋/2)²]. The [half-degree first](https://dlmf.nist.gov/14.5.E21) and [second](https://dlmf.nist.gov/14.5.E23) kind formulas turn those denominator entries into K((1+x)/2) and K((1−x)/2) respectively, up to interchange; the sum is symmetric. Rescaling J to ρ supplies exactly 1/c². The previous independent Jacobi argument rules out endpoint atoms or other singular mass. The actual spectral transform of e_n is √n p_n(x), by the same recurrence with the *physical* polynomial left solution, normalized at n=1.

**Low and near-maximum density are both suppressed for finite volume.** With H_n^odd=Σ_{k=1}^n(2k−1)⁻¹, the true edge polynomial satisfies p_n(1)=H_n^odd. Indeed its increment has conserved flux (2n−1)[p_n(1)−p_{n−1}(1)]=1; p_n(−1)=(−1)^{n−1}p_n(1). The standard [elliptic endpoint expansion](https://dlmf.nist.gov/19.12.E1) gives K(1−t)=(1/2)log(16/t)+O(t|log t|). Thus for fixed n,

    Pr_n[ρ≤ε] = Pr_n[ρ≥4c²−ε]
            ∼ (8n/c²)(H_n^odd)² ε / log²(64c²/ε),     ε↓0.

The integral estimate follows by differentiation of ε/log²(64c²/ε), not by replacing the measure by a point value at an endpoint. At fixed n the density itself tends slowly to *zero* there. Taking n→∞ first produces the earlier arcsine law, which instead has *divergent* endpoint density and probability asymptotic √ε/(πc) with c>0. Both edge probabilities tend to zero; it is the power law and the order of the limiting density profile that differ. In particular the statewise inverse-density moment ∫E⁻ᵖdμ_n is finite exactly for p≤1 among positive p (log-squared suppression makes the borderline finite), not just for p<1/2 as in the bulk-first arcsine law. These are threshold properties of the geometric density observable, not the uncalibrated two-sided zero spectral weight of the Hamiltonian constraint.

Lean 4.37.1 LQCExponentialEllipticDensitySpectralMeasure.lean certifies the recurrence, all-n uniqueness/flux of its physical edge solution, cut numerator and rescaling identities. Legendre function Weyl theory, Stieltjes inversion and scalar-gated distribution limits are analytic.
