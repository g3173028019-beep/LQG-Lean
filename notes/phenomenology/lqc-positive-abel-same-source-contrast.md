[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive, same-source physical-zero spectral test across two real LQC domains

This is for the original orientation-even negative-exponential constraint of [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) with [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190), for **all** a,q>0. The earlier limiting mixed Green contact is real, hence does not by itself compare positive group-averaging responses. Here the readout is itself positive, is realized on one and the same scalar-slab source, and quantitatively distinguishes the two self-adjoint domains arbitrarily close to zero.

For a self-adjoint constraint A and source v let

    D_A(ε;v)=〈v,(ε/π)(A²+ε²)^−1 v〉=(ε/π)||(A−iε)^−1v||²,     ε>0.

Equivalently this is group averaging with e^(−ε|s|) in the auxiliary group time s and factor 1/(2π). Retain the cosine domain A_c, sine domain A_s, full zero tail solutions U_n, V_n, cutoffs f_n=ζU_n, g_n=ζV_n, and compact-scalar-slab sources h_n=S*f_n, k_n=S*g_n of the [true all-volume scattering proof](lqc-full-exponential-right-endpoint-scattering.md). U_n and V_n are actual homogeneous solutions and can be continued back to every finite scalar value. Their resolvents below are those of the full infinite difference operator.

## Matched domain and unique auxiliary solution

Use a nonzero finite combination k=Σ c_n k_n, with g=Σ c_n g_n. In the matched domain k=A_s g. Because the [past-zero theorem](lqc-negative-exponential-no-zero-point-spectrum.md) shows there is no auxiliary point state at zero, the spectral theorem gives the exact asymptotic

    D_s(ε;k)=(ε/π)[||g||²+o(1)],       ∫ E^−2 dμ_k^s(E)=||g||².

The difference domain does not even have k in its range: if A_c w=k then w−g∈ker S*, whereas the same past theorem ruled out *every* auxiliary L² distributional zero solution. Hence w=g, impossible by its nonvanishing boundary Wronskian with the corresponding cosine vector in Dom A_c. The next quantitative estimate does not deduce a rate from this purely qualitative argument.

## A physical zero wave gives a scale-uniform lower bound for the unmatched source

Put U=Σ c_n U_n. Its Wronskian with Σ c_n V_n is W=a d Σ n|c_n|²>0 (conjugate-linear first pairing). Although this global homogeneous solution does not lie in auxiliary L², the preparation k is supported in a fixed scalar slab. Its exact overlap is

    〈U,k〉_slab=−W.

Indeed its integrand is −∂φ[ζ'〈U,V〉]−ζ'(〈U,V'〉−〈U',V〉), with ∫ζ'=1. No arbitrary comparison wave or spectral boundary condition enters that numerator.

At the scalar past end t=φ, E_t=(||U'||²+〈U,H(t)U〉)/2 is nondecreasing to the future since H'=2a q exp(2at)N²≥0. Thus ||U'(t)||≤C and ||U(t)||≤C(1+|t|) for t≤t₀; at the right end U is auxiliary-square-integrable. Cut U smoothly from zero to one on [−2T,−T], keeping it identically one over the entire original source slab and at the right. The resulting F_T lies in Dom A_c, since it has the fully coupled cosine tail and only a scalar-compact minimal-domain modification of f. Its numerator 〈F_T,k〉 is exactly −W for every sufficiently large T. Its true residual is only −χ_T'' U−2χ_T' U', supported on that long left transition; hence

    ||A_c F_T||²≤C/T,            ||F_T||²≤C T³.

For fixed finite channel set the bounds are uniform, with both right sides multiplied by Σ|c_n|². Self-adjoint resolvent duality now yields

    W² ≤ ||(A_c−iε)^−1 k||² [||A_c F_T||²+ε²||F_T||²].

Choose T=ε^−1/2 to balance the two errors. For every sufficiently small ε we obtain

    D_c(ε;k) ≥ c_J √ε Σ|c_n|²,
    D_c(ε;k)/D_s(ε;k) ≥ c'_J /√ε.                          (1)

The constants are positive for any fixed set J of distinct nonzero channels and the comparison is uniform over every nonzero superposition in that set. For the cosine sources h and reversed domain labels the same construction uses sine test waves and the opposite Wronskian sign, giving the identical inequality. These are arbitrarily high finite-dimensional subspaces, not multiple values of a single truncated parameter.

## A spectral fractional-domain distinction and the exact limitation

With the same compact-scalar k the matched physical spectral measure has a finite inverse second moment. The unmatched one satisfies the strictly stronger exclusion

    ∫_{|E|≤1}|E|^(−3/2) dμ_k^c(E)=∞,
    k ∉ Dom |A_c|^(−3/4),           k ∈ Dom |A_s|^(−1).

Indeed if the first integral were finite, dominated convergence of √ε/(E²+ε²), bounded by |E|^−3/2 and tending to zero for E≠0, would imply √ε ||(A_c−iε)^−1 k||²→0, contradicting (1). The large-|E| tail is harmless and there is no point mass. Equivalently even a sharp symmetric energy window cannot satisfy μ_k^c([−r,r])=o(r^(3/2)) as r→0: that assumption makes the same rescaled Abel integral tend to zero by integrating the cumulative distribution by parts and scaling r=εs. In the matched domain μ_k^s([−r,r])=o(r²) by k=A_sg and absence of a zero atom.

Thus not only the real part of a Green function but a *positive near-zero spectral readout* on actual identical sources depends on the allowed self-adjoint realization. (1) does not assert that D_c has a finite nonzero limit: a rate between √ε and a constant, or a more singular limit, is not excluded. In particular one must not use (1) by itself to claim that the ultimate continuum Dirac Born norms differ in a particular normalization.

The leaf `LQG.Phenomenology.LQCExponentialPositiveAbelContrast` verifies the full cutoff source, exact slab Wronskian primitive, self-adjoint resolvent test norm and optimized cutoff balance, plus the inverse-moment majorant. The spectral inequalities and domain comparison are proved analytically above.
