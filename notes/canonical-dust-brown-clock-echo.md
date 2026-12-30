[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A sharp microscopic time scale and rank-sensitive echo distinguishing the two ORIGINAL positive dust clocks

Take the 4³ dynamically accessible Brown null contact and full Gauss packet in `canonical-dust-brown-null-quantum.md`. Evolve the SAME centered quantum state with the two actual positive Hamiltonians (not a sudden single-vertex generator). Their pure-state fidelity at dust proper time τ=ℏ^(3/4)u has a computable fixed-u limit. Its long-u decay measures the number of INDEPENDENT local null primitive fluctuations, not just the number of material layers or a one-coordinate square-root surrogate. The previous four-layer source proves that number is at least two.

Let i range over the odd-layer vertices and let r=dim span{dR_i(z*)} on the full regular Gauss-reduced tangent. All L_i commute and every dR_i has a common nonzero bracket with the regular even-layer energy J. In particular r≥2 by `canonical-dust-brown-layer-split.md`: its common J perturbation and alternating transverse-radius perturbation give an invertible 2×2 response matrix for two odd layers. We do not equate r to the raw number of zero sites. Choose a centered nondegenerate Gaussian tangent; in simultaneous quadrature coordinates, after whitening, p is a standard r-dimensional normal vector and S(p)=Σ_i sqrt(|ℓ_i(p)|), with linear forms spanning its dual. The true Brown tangent at this time scale is exp(−iuS); the true Gaussian-dust tangent after removing its classical energy phase is the identity, since each C_i is nonzero and its smooth centered primitive is only O(√ℏ). The strong-resolvent core argument for the corresponding honest finite-graph positive generators gives
    
    lim |〈U_G(ℏ^(3/4)u)Ψ_ℏ,U_B(ℏ^(3/4)u)Ψ_ℏ〉|²
       = |A(u)|²,     A(u)=E exp(−iu S(p)).
    
Any proper-time difference o(ℏ^(3/4)) instead has fidelity tending to one by compact-u convergence of the strongly continuous groups on the packet. The expansion is 1−Var(S)u²+O(u⁴) with positive variance. For EACH fixed u≠0 the overlap is strictly below one, since S has a nondegenerate continuous law. This proves a sharp onset scale for physically distinguishable evolution of this prepared family, not a uniform state-independent speed limit.

**Actual tangent probability, including the large-u constant.** Put b(ω)=Σ_i sqrt(|ℓ_i(ω)|) on the unit sphere in the r-dimensional quadrature span. The function need not be smooth across its individual zero hyperplanes, but is continuous, strictly positive and bounded above and below because the forms span. In polar coordinates p=xω, t=S(p)=sqrt(x)b(ω). Its one-sided density is therefore, for t>0,
    
    f(t) = [2/(2π)^(r/2)] t^(2r−1)
           ∫_{S^(r−1)} b(ω)^(−2r) exp(−t⁴/(2b(ω)⁴)) dω.
    
It is smooth in t on the closed half-line, all derivatives decay rapidly at infinity, and f(t)=K t^(2r−1)+O(t^(2r+3)) near zero, where K=[2/(2π)^(r/2)]∫ b^(−2r)dω>0. No angular derivatives of b are used. By one-sided integration by parts the echo amplitude has the actual nonzero leading coefficient
    
    A(u) = K(2r−1)!/(iu)^(2r) + o(|u|^(−2r)).
    
Thus the squared fidelity falls as K²[(2r−1)!]² |u|^(−4r), at least as fast as |u|^(−8) here, not the |u|^(−4) of a single aggregate normal. In operational terms projection onto the Gaussian-evolved reference accepts that hypothesis with probability one and the Brown clock with the displayed fidelity. By taking the semiclassical limit first for each u and then u→∞, one gets diagonal sequences of actual experiments with vanishing proper time and asymptotically orthogonal outcomes. The result does NOT assert the same expression uniformly for arbitrary u(ℏ)→∞, nor a macroscopic post-contact quantum history. It is compatible with finite unscaled energy and unitary evolution on both clocks.

**Receipt scope.** The core checks the radial-power substitution, independent-rank exponent bound and characteristic-function curvature identity. The full positive-Hamiltonian comparison and density asymptotics are analytical; rank at least two is based on the independently checked full-clover four-layer jet.
