[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact soft-site scaling in the actual radiation LQC spectrum and nonuniform bound for a distinct positive physical-slice density ordering

Use the original radiation dominated LQC clock difference operator of Pawłowski–Pierini–Wilson-Ewing [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Phys.Rev.D90.123538, Eqs.34–36. The earlier radiation-lqc-flux-spectrum.md and radiation-lqc-weyl-density.md proved its true unique evolution, pure ac spectrum and spectral formula, including the actual first-site boundary factor. We now examine a different and physically important regime ε→0⁺ of these original positive superselection semilattices. The minimum-volume site becomes arbitrarily small in this direct family, and its physical clock spectral weight develops a universal half-Cauchy law after an exact scaling, with a logarithmically enhanced first moment. This also yields a distinct positivity-preserving *physical deparametrized square-sandwich ordering* of matter density whose norm cannot be uniformly bounded across the semilattice labels. We explicitly distinguish that ordering from the source's conveniently chosen gravitational density operator Eq.50, so this is not an assertion that their stated bound for that operator is wrong.

## 1. Actual fractional Jacobi recurrence and a true soft first site

Recall ν_n=ε+4n, d_n=ν_n^(1/3), w_n=ν_n^-2/3, c_n=(ν_n+2)^(2/3), r_n=1/c_n and true first-site boundary c_b=(max(ε−2,0))^(2/3). In the small-ε range ε<2, c_b=0 exactly. The source's scaled Hamiltonian H=Θ/κ₀ on the weighted variables u=dψ obeys exact transfer
    p_n=p_(n−1)−ζ² w_n u_n,
    u_(n+1)=u_n+r_n p_n,
where E=ζ²=ω²/κ₀ and the boundary is p_-1=c_b u₀=0 for the chosen small offsets. The genuine Hilbert norm is Σw_n|u_n|². The soft site weight w₀=ε^-2/3→∞ and c₀=(ε+2)^(2/3) stays bounded positive. For every fixed ε>0 this is exactly the published original semilattice with zero-volume state excluded, not an inclusion of ν=0 or a changed ordering.

The right tail n≥1, unlike the first site, has uniformly nonzero lower volume ν_n≥4 when ε→0. Apply the exact scaled Jost Volterra construction of radiation-lqc-weyl-density.md there, with outgoing phase sum starting at n=1 (S₁=0). Its summable transfer error estimate uses w_n,r_n only for n≥1, which are uniformly bounded on that tail and have uniform ℓ¹ sums of |r_n−w_n| and w_n². Hence at small complex ζ in upper half-plane, uniformly as ε→0,
    u₁^+(ζ)=1+O(|ζ|), p₀^+(ζ)=iζ+O(|ζ|²).
No large first-site w₀ has been allowed to contaminate this tail normalization. Propagate *exactly* through the one soft-site transfer:
    u₀^+=u₁^+−r₀ p₀^+ = 1+O(|ζ|),
    p_-1^+=p₀^++ζ² w₀ u₀^+
       = iζ+ζ² w₀+O(|ζ|²+|ζ|³ w₀).
Changing the additive reference phase relative to the previous n=0 Jost construction does not affect the real-energy flux normalization or the scalar resolvent ratio: the basis still has Wronskian 2iζ on real ζ>0. For the actual c_b=0 boundary, B(ζ)=−p_-1^+ is the Weyl residual; on real positive ζ the preceding formula gives
    |B(ζ)|² = ζ²[1+(w₀ζ)²][1+O(ζ)]
uniformly as ε→0 for all 0<ζ≤ζ₀ with sufficiently small fixed ζ₀. The relative bound is uniform because the absolute residual error divided by ζ√(1+(w₀ζ)²) is O(ζ). This retains the exact soft-site size even at ζ~1/w₀ rather than taking the fixed-ε threshold expansion first.

## 2. Universal half-Cauchy law and first clock-frequency moment

Let μ_ε be the spectral probability measure of actual normalized minimum-site vector δ₀ in the original unweighted gravitational ℓ², at the physical clock slice A_γ=0, for H=Θ/κ₀. From the exact Weyl density derived in the preceding note, with E=ζ²,
    dμ_ε/dζ = 2w₀ ζ²/(π |B(ζ)|²)
            = [2w₀/(π(1+(w₀ζ)²))][1+O(ζ)]
on this uniform infrared interval. Therefore the rescaled actual positive physical frequency variable
    Y = w₀ √H
has a weak threshold limit given by the normalized half-Cauchy density 2/[π(1+Y²)] on Y≥0. To justify the full probability limit, for any fixed R>0 the rescaled density on [0,R] converges uniformly relative to that limiting formula (error O(R/w₀)), and the limiting mass tends to one as R→∞. Every original μ_ε is a probability measure, so the same fact implies tightness of the rescaled laws and hence weak convergence. In terms of the true positive Maxwell clock momentum Π_γ=(ħ/3)√Θ, this is scaling by 3w₀/(ħ√κ₀). The source's spectrum remains purely absolutely continuous for every positive ε, but the minimum-site states do not have a uniform typical clock-frequency scale as ε→0.

A more delicate first moment is accessible exactly. On [0,ζ₀],
    ∫ ζ dμ_ε = [1/(π w₀)] log(1+w₀² ζ₀²)+O(1/w₀).
Indeed the stated O(ζ) relative error contributes at most a constant times ∫₀^ζ0 [w₀ ζ²/(1+w₀² ζ²)] dζ=O(1/w₀). Above ζ₀ use the true original diagonal matrix element
    <δ₀,H δ₀>=d₀² c₀ = c₀/w₀
with c_b=0. Since H≥0, the tail first moment ∫_(ζ≥ζ₀) ζ dμ is at most ζ₀^-1∫ ζ² dμ = c₀/(w₀ ζ₀)=O(1/w₀). Thus the complete spectral first moment has the precise asymptotic
    <δ₀,√H δ₀> = (2/π)(log w₀)/w₀ + O(1/w₀).
This is a genuine logarithmic quantum spectral effect, not a numerical half-Cauchy fit; the divergence of the scaled half-Cauchy first moment is cut off by the rest of the actual operator spectrum. For every fixed ε all these moments remain finite, and there is no actual normalizable zero-frequency site state.

## 3. Physical-slice positive square sandwich and its distinct density scale

The source describes a convenient factor ordering for the gravitational density ρ̃=ρ_c sin² b at the clock slice (Eqs.49–52), with spectrum bounded by its ρ_c. We do not identify it with the following noncommuting direct square sandwich. Instead explicitly choose a physical-slice operator by first using the positive clock evolution Π_γ=(ħ/3)√Θ and the volume inverse factors of their kinematical positive sandwich, then completing the square *at that physical slice*. Denote the source's fixed volume normalization by α_V (so volume is |α_V ν|). The resulting well-defined positive ordering is
    ρ_sand,ε=(ħ² κ₀/(6 α_V^(4/3))) A_ε²,
    A_ε=d^-1 √H d^-1.
Indeed their original kinematical matter density form is (3/2)[|α_Vν|^-1/3 Π_γ |α_Vν|^-1/3]^2; literal deparametrized substitution for Π_γ inside the sandwich gives the displayed constants, since |ν|^-1/3=d^-1. This substitution makes physical-ordering choices because √Θ and d do not commute; it is not an assertion that direct kinematical operators acting on a constrained wavefunction already equal this square. By positive-frequency clock unitarity any equal-clock positive operator on the gravitational Hilbert space defines its relational translates. The source's different ordering that gives an exactly sin² b operator remains unchanged and may be preferred for other reasons.

For completeness A_ε is bounded positive for each fixed ε. The true quadratic form of H on finite sequences is the positive weighted sum from radiation-lqc-flux-spectrum.md. Using |a−b|²≤2(|a|²+|b|²) on each link,
    <ψ,Hψ> ≤ C_ε Σ d_n^4 |ψ_n|²
for finite sequences, because (c_n+c_(n−1))/d_n² is bounded in n for every fixed positive ε. This inequality extends by finite-sequence approximation in the comparison multiplication form to the closed positive form of H. The operator-monotonic square root on the positive half-line (form version of the Löwner–Heinz inequality) then gives √H≤√C_ε d² in quadratic forms. Hence the positive form d^-1 √H d^-1 on finite sequences is bounded by √C_ε ||ψ||² and uniquely extends to a bounded positive operator A_ε on the physical slice. This construction is valid even though C_ε is not asserted uniform near zero offset. The vector δ₀ is in the necessary domains since it has finite support and d_0>0, so its evaluated matrix element is completely fixed by the actual spectral moment above.

Specifically
    <δ₀,A_ε δ₀>= w₀ <δ₀,√H δ₀>
                   = (2/π) log w₀+O(1).
Thus the positive density square has the lower bound
    <δ₀,ρ_sand,ε δ₀>
      ≥ (ħ² κ₀/(6 α_V^(4/3))) [(2/π)log w₀+O(1)]² → ∞
by ordinary Cauchy–Schwarz for A_ε and a unit vector. In particular this natural explicitly stated alternative square-sandwich ordering has no uniform Planck-density upper bound across these original semilattice labels: its supremum in this family grows at least logarithmically squared (log w₀=(2/3)|log ε|). For each strictly positive label it is bounded and nonnegative; no claim of negative density or unbounded operator at a fixed sector is made. It is the interaction of the physical clock square root and inverse volume near the actual soft site that produces this enhancement, not a new arbitrary Lorentzian Hamiltonian.

This is a concrete lesson about noncommuting positive density orderings in the actual radiation clock theory. It does not refute the source's separately chosen bounded gravitational sin² b operator, nor show that sharply peaked semiclassical states violate its density bound. The specific state here is an exact localized minimum-volume basis state, not a large-volume semiclassical packet, and it probes the limit in allowed superselection offsets. The half-Cauchy spectral scaling and logarithmic moment are properties of the source's exact difference operator regardless of whether one adopts this alternative density observable.

Proof status: RadiationLQCSoftSiteDensity.lean checks the exact backward soft-site transfer and physical square-sandwich arithmetic. The actual uniform tail Weyl construction, full spectral moment asymptotic, operator form comparison and physical ordering distinction are analytical proofs in this note, based exclusively on the original fractional-power recurrence.
