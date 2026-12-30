[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The energy cost of changing the AL graph law: an exact Fisher limit for real TT gravitons

**Question.** Every *fixed* normal state of physical free linearized GR gives the AL Haar law for a sufficiently sharp U(1)³ graph. But what if one prepares an entirely different state at each tube radius to defeat Haar? An o(ε⁻⁴) energy budget still cannot do it. At the threshold the minimum energy is explicit for **any prescribed joint graph histogram**, not just Gaussian or coherent preparations. The group here is the actual U(1)³ *linearized* holonomy group. The preceding SU(2) path-ordered Wilson energy result is a different non-Abelian observable with a different bare scaling.

## The physical energy metric of the graph

Work in the same flat-torus, two-helicity, nonzero-mode TT Fock space. For d independent primitive real graph components (for gauge-invariant quantities one can choose a primitive independent integer cycle basis) write
    
    X_{a,ε}=a†(u_a)+a(u_a),         W_a=exp(i X_{a,ε}),
    U z=Σ_a z_a u_a,       G_ε=U*U,       K_ε=U*ωU,       H=dΓ(ω),      ω=|k| .

Use the unscaled line integrals of B=2δA for consistency with graviton-sharp-polymer-shadow-and-lost-state.md; for the actual δA divide the limiting G and K coefficients by four. Choose real spatial oscillator modes. For each mode j the u_{a,j} have a common σ_j,γ-dependent complex phase times the real projection of the different graph currents, so all overlaps U*ω^p U below are **real symmetric**, including with p negative. The spatial TT calculation gives
    
    ε³ G_ε → Q>0,       zᵀQz = (1+γ²)/(64√π) Σ_e ∫ [|j_e(z)|²+(j_e(z)·t)²] ds .
    
In particular on a graph with independent edges this is a positive 3×3 block on each edge, not a scalar product of its length alone. For a fixed nonzero charge z, normalize the weights |(Uz)_j|² and measure the frequency r=εω_j. The Laplace transform at s≥0 of r² equals zᵀG_(ε√(1+s))z/(zᵀG_εz), which tends to (1+s)^(-3/2). Thus the frequency law tends to 4r²e^(−r²)dr/√π. All positive moments needed here converge: exponential moments of r² at any fixed positive coefficient <1 are uniformly bounded by the same ratio of widths. By polarization,
    
    ε⁴ K_ε → K_*=(2/√π)Q,         ε⁵ U*ω²U → (3/2)Q.
    
Also ε² U*ω⁻¹U → (2/√π)Q, by using ω⁻¹=(2/√π)∫₀∞ exp(−s²ω²)ds and the previous width estimate. After s=εr the dominating profile is C(1+r²)^(-3/2) below a fixed width, and the remaining high-width torus tail is harmless because ω≥1.

## Exact asymptotic minimum for a full graph distribution

Let dθ be normalized Haar measure on T^d, and μ_ε the joint W probability for any normal graviton state ρ_ε of finite expected physical energy. If μ_ε converges weakly to μ, then
    
    liminf ε⁴ Tr(ρ_ε H) ≥ I_K*(μ),
    I_K*(p dθ) = ∫ (∇√p)ᵀ K_* (∇√p) dθ,   when √p∈H¹(T^d),
    
and I_K*=+∞ if μ is singular or its density lacks that square-root regularity. Conversely, every such p can be prepared with graph distribution **exactly** p dθ at every sufficiently small cutoff and with equality in the energy limit. This is the Fisher information with a factor ¼ in the usual density-gradient convention. In particular any family with energy o(ε⁻⁴) has Haar as its only possible subsequential graph law, hence actually converges to Haar. To get an asymptotically exact flat/smooth classical graph configuration (a point law) requires more than any fixed multiple of ε⁻⁴. These are statements about a fixed finite graph, not about a graph-dependent gravitational collapse bound.

**Lower bound in the original Fock space, not a variational ansatz.** Use the true collective modes h_a=(ωU K_ε⁻¹)_a and write X'_a=Re a(h_a), Y_a=Im a(h_a), i.e. Y_a=[a(h_a)−a†(h_a)]/(2i). Then W_b* Y_a W_b=Y_a+δ_ab, and all Y_a commute with each other because their overlaps are real. As a one-particle positive form,
    
    Σ_ab |h_a〉K_ε,ab〈h_b| = ωU K_ε⁻¹ U*ω ≤ ω
    
(the middle normalized factor is the orthogonal projection onto the range of ω^(1/2)U). Second quantization and the actual raising/lowering commutator thus give
    
    H ≥ YᵀK_εY − ½ Tr(K_ε⁻¹ U*ω²U).
    
We dropped the positive X'ᵀK_εX'. The stated remainder is O(ε⁻¹), negligible after multiplying by ε⁴. The identity is first established on the finite-particle core and then by the energy form; W-dependent smooth bounded multipliers preserve the needed Y domains by the displayed CCR. For every smooth real vector field b on the torus, complete the square with Y−i(ε⁴K_ε)⁻¹ b(W) and use [Y_a,f(W)]=−i∂_a f(W). For pure or mixed states this gives
    
    ε⁴〈H〉+o(1) ≥ ∫ [div b − bᵀ(ε⁴K_ε)⁻¹ b] dμ_ε .
    
Take the weak limit, then the supremum over b. On a smooth positive density, integration by parts and pointwise square completion give I_K*. For an arbitrary probability this dual formula is lower semicontinuous. To check the extended-value statement, convolve a finite-dual-cost μ with a positive torus approximate identity: Jensen applied to the quadratic term bounds the smoothed dual costs by the original one. The square roots of the smooth densities are then bounded in H¹; Rellich gives an L²-convergent subsequence with squared density equal to μ. Conversely H¹ square-root densities have the stated variational cost: integrate by parts and approximate b=−K_*∇√p/√p in the weighted L²(p), setting it zero on {p=0} where the weak gradient of √p vanishes a.e.

**Sharp upper bound and exact preparation.** In the vacuum the folded Gaussian graph density g_ε is smooth, strictly positive, and its n Fourier coefficient is exp(−nᵀG_ε n/2). The diverging smallest eigenvalue of G_ε makes g_ε→1 with all derivatives exponentially fast. For any smooth Fourier polynomial f(W),
    
    〈f(W)Ω,H f(W)Ω〉 = ∫ (∇f)^*K_ε∇f ·g_ε dθ .
    
This is an identity in the *physical* Hamiltonian: W^nΩ is the coherent vector of displacement iUn, hence the nm matrix element is nᵀK_εm exp[−(n−m)ᵀG_ε(n−m)/2]. The closure extends to f∈H¹. Prepare f_ε(W)Ω with f_ε=√(p/g_ε). This vector has norm one, its graph law is exactly p dθ by construction, and the scaled energy tends to I_K*(p dθ). Thus a sequence of true, generally non-Gaussian, graviton preparations attains the bound. For example, on one compact loop, p=1+b cos θ with |b|≤1 has
    
    I_K*(p dθ)= K_* [1−√(1−b²)]/4 .
    
Indeed ∫ b²sin²θ/(1+b cosθ) dθ=1−√(1−b²), also by continuity at |b|=1. The b=1 preparation has nodes but its square root remains H¹.

## A single compact-character visibility, and why a coherent displacement is not the answer

For one independent real graph charge write κ_ε=〈u,ωu〉. For any 0<η<1 the infimum expected H subject only to |Tr(ρ W)|≥η satisfies
    
    lim (inf 〈H〉)/κ_ε = J(η) = sup_{b≥0} [m(b)+bη],
    m(b)= lowest periodic eigenvalue of −∂²_θ − b cos θ .

Shift the origin to make the desired character real. Minimizing the just-derived graph functional at this moment constraint is the Rayleigh problem for the periodic Mathieu rotor. Its strictly positive ground function is simple; −m'(b)=〈cos θ〉 rises continuously from zero to one (strict concavity follows by the usual spectral derivative, since the ground state is not an eigenvector of cos; a narrow bump shows m(b)/b→−1). Thus ground densities attain each 0<η<1. Compactness of graph probabilities gives the lower asymptotic infimum, and the exact p preparations above give the upper one. The standard circle uncertainty extremizer is not new; see [Řeháček et al.](https://arxiv.org/abs/0712.0230) and the [Mathieu characteristic convention](https://dlmf.nist.gov/28.2). Here the content is its **sharp coefficient for the real free gravitational Hamiltonian of a sharpened embedded loop**. In that convention m(b)=a₀(−2b)/4; the [small-coupling expansion](https://dlmf.nist.gov/28.6) gives J(η)=η²/2+O(η⁴). A coherent displacement alone changes the phase, not the exponentially small vacuum modulus of an unscaled large Wilson character.

There is a separate, much cheaper threshold for *critical*, already attenuated linearized variables Y=ε^(3/2)X. Their finite joint mode marginal in any state of E=o(ε⁻¹) has trace distance tending to zero from the vacuum marginal: expected occupation of the graph-mode subspace P is at most ‖ω⁻¹/²P‖²E=[(2/√π)ε+o(ε)]E, using the positive and negative frequency Gram matrices above. To shift the mean of those noncompact variables by a fixed vector μ, the exact minimum energy (over all states, attained by a coherent vector) is μᵀ[ε³ U*ω⁻¹U]⁻¹μ/4, so εE_min→(√π/8) μᵀQ⁻¹μ. These thresholds answer different experimental questions: ε⁻¹ to modify the critically weakened detector; ε⁻⁴ to maintain nonzero compact visibility of an **unweakened sharp graph**. No corresponding threshold for arbitrary nonlinear SU(2) loops is inferred here.

Native LQG.Kinematics.ALTTWilsonVisibilityCost, SHA 2df371e65a10bc97066d7b08915b144d0cb9af962d9d97ec0f3b46c3c16e5695, checks the noncommuting collective Fock oscillator/energy identity on polynomial coefficients, the translated spectrum and its squared-energy action, and the arbitrary-band energy square completion. The Fourier-kernel, Fock form, compact variational convergence and optimal preparations are analytic proofs.
