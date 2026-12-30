[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The other metric coefficient in polarized quantum Gowdy is not another log-correlated field

In areal gauge the transverse Killing block is governed by P, but the base metric t^(-1/2)exp(λ/2)(−dt²+dx²) depends on the Einstein momentum quadrature λ_x=2t P_t P_x. We compute its actual equal-time physical-vacuum fluctuation and distinguish which local readouts survive. This closes a sector that the transverse orbit-length reconstruction alone does not control. The homogeneous integration constant λ̄ is deliberately excluded. See [Torre](https://arxiv.org/abs/gr-qc/0206083) on the polarized model's metric-operator issue, and [Corichi–Cortez–Mena Marugán](https://arxiv.org/abs/gr-qc/0603006) for the preferred unitary scalar field. We do not attribute a failure of their unitary evolution to the following composite-operator issue.

## The true Einstein constraint on the actual canonical slice

Use circle length L=2π, S=(κ/2)∫t(P_t²−P_x²)dxdt, ξ=√(κt)P, π=ξ_t, and the massless preferred reference vacuum **at the observed positive area time t**. The nonzero modes of ξ are (ℏ/(2L|n|))^(1/2)[a_n exp(inx)+h.c.]. The mode-dependent canonical momentum of P is π_P=√(κt)(π−ξ/(2t)). With symmetric Wick ordering, J=:(π ξ_x+ξ_x π)/2:, B=:ξ²:, and the inverse angular derivative on the mean-zero subspace,

    λ−λ̄=(2/κ) ∂_x⁻¹ (J−J̄) − [B−B̄]/(2κt).

This follows from the actual λ constraint: :ξ ξ_x:=∂xB/2. Its zero-integral condition is J̄=0 on the translation-invariant physical subspace. The local J modes and the rescaling term are both required. Dropping the second is not the same λ. All hat coefficients and aperture pairings use dμ=dx/L.

At each k≠0 put n=|k| and H_n=Σ_{j=1}^n 1/j. For the reconstructed mode's vacuum vector the exact result is

    V_n = ||λhat_k Ω||²
        = (ℏ²/(κ²L²)) [(n−1/n)/3 + (2H_n/n−1/n²)/(4t²)].

In particular the leading growth is proportional to n, *not* 1/n as for P. The complete vacuum-vector smearing domain of this λ−λ̄ distribution is precisely H^(1/2)(S¹) modulo its irrelevant constant mode. Smooth local smearings have a norm-convergent two-particle vacuum vector. Averaging over a hard interval of angular length 0<u<L does not: the mode cutoff n≤N gives variance [4ℏ²/(3κ²L⁴)]log N+O_t,u(1). At a point the corresponding leading divergence is [ℏ²/(3κ²L²)]N². A deterministic Wick constant cannot cancel a divergence in a two-particle vector.

This domain statement concerns the specified massless snapshot; no assertion that the complete finite-time formula is unchanged after evolving a distinguishable different vacuum. λ(f) for nonconstant anchored f alone does not preserve the residual constraint. The invariant *squared-readout* quadratic form ∫dμ(a) ||λ(f translated by a) Ψ||² has exactly the above expectation on the physical vacuum, so imposing translations does not remove the aperture obstruction. Averaging the unsquared linear reading instead discards its nonzero Fourier modes and would ask a different question.

## Vacuum spectral calculation

In Jhat_k Ω two creation labels j,l must satisfy j+l=−k. Its symmetric coefficient is [ℏ/(4L)]sqrt(|jl|)(sign j+sign l). Only same signs survive. Doubling the squared symmetric kernel for the bosonic norm gives

    ||Jhat_k Ω||² = (ℏ²/(12L²)) n(n²−1),

since Σ_{j=1}^{n−1}j(n−j)=n(n²−1)/6. In contrast Bhat_k Ω has coefficient ℏ/[2L sqrt(|jl|)] for *all* pairs. The reciprocal sum splits as

    Σ_{j+l=n, j,l≠0} 1/|jl|
      = 2H_(n−1)/n + 2Σ_{s≥1} 1/[s(s+n)]
      = (4H_n−2/n)/n.

The second equality telescopes. Hence ||Bhat_k Ω||²=(ℏ²/L²)(2H_n/n−1/n²). The J/B pair coefficients in this mode convention are real; dividing Jhat_k by ik makes the cross term in the squared norm purely imaginary. Adding the two terms gives V_n above. Distinct k are orthogonal by total-momentum conservation, so λ(f)Ω exists iff Σ_{k≠0}|fhat_k|²V_|k| is finite. For the interval use |fhat_k|²=2(1−cos ku)/(L²k²). This is a quadratic, non-Gaussian field. In particular one cannot invoke the subcritical **log-Gaussian** formula for P to assert existence of the longitudinal proper length density exp(λ/4).

## A positive spectral law for a clean, shape-corrected longitudinal observable

One natural metric combination *can* be treated without guessing how to exponentiate a distribution at a point. Let Λ=λ−λ̄+(B−B̄)/(2κt); classically the compensator is the centred P²/2 already measurable from the orbit shape. For the single angular harmonic Λ_n=∫cos(nx)Λ(x)dμ(x), n≥2, the true massless snapshot gives the exact quantum characteristic function

    〈Ω,exp(is Λ_n)Ω〉 = [cosh(ηs)]^(−r_n),
    η=ℏ/(κL),                 r_n=(n²−1)/(6n).

At n=1 this corrected harmonic annihilates the vacuum. One can use a fixed angular anchor or average the **spectral probability** over anchor translations; the resulting POVM is invariant and has precisely this law on Ω. This is not the spectral law of the identically zero compressed first moment P₀Λ_nP₀.

To verify it, the equal-time canonical pair gives the usual two commuting c=1 chiral oscillator currents. In modes Jhat_k=(ℏ/L)(L_k−Lbar_(−k)), up to a simultaneous harmless sign/index orientation. The chiral generators L_k=½Σ_m :α_(k−m) α_m: have [α_m,α_j]=m δ_(m+j,0); their Virasoro commutator has central n(n²−1)/12 from the same finite pair sum. Smooth real harmonic smearings implement self-adjoint chiral generators on the standard current core; see [Fewster–Hollands](https://arxiv.org/abs/1805.04281) for the CFT stress-tensor framework. For each chirality define K_+=L_(-n)/n, K_−=L_n/n, K₀=L₀/n+(n²−1)/(24n). These generators close [K_−,K_+]=2K₀ and [K₀,K_±]=±K_±. Their vacuum is the lowest-weight vector of weight h=(n²−1)/(24n). In the normalized vacuum-generated ladder the squared raising coefficient from rung j is (j+1)(2h+j). The Jacobi Carleman sum diverges; no extra self-adjoint extension at large rung has been chosen.

For the chiral generator G=K_++K_−, the j-th component of exp(isG)Ω is i^j sech(s)^(2h) sqrt[(2h)_j/j!] tanh(s)^j. Substitution into the tridiagonal evolution gives its derivative via j/tanh s−(j+2h)tanh s, with the s=0 value obtained by continuity; its norm is one by the binomial series. A phase rotation makes (K_+−K_−)/i have the same vacuum characteristic. The actual spatial primitive of J against cos(nx) carries η in front of this harmonic for each chirality; the two vacuum laws multiply, giving r_n=4h. The variance r_n η² agrees independently with the chiral term of V_n divided by two for a cosine. This is a Gowdy observable on a massless reference slice, not a claim that the full evolving Gowdy Hamiltonian is a chiral conformal Hamiltonian.

For clarity the resulting real spectral density at n≥2 is
    2^(r_n−2) |Γ((r_n+i z/η)/2)|² / [π η Γ(r_n)].
It follows from the Fourier beta integral and its tails are proportional to |z|^(r_n−1)exp(−π|z|/(2η)). Thus the expectation of exp(aΛ_n) is finite exactly for |a|<π/(2η), with value cos(aη)^(-r_n), and Ω belongs to the operator domain of exp(aΛ_n) only for |a|<π/(4η). This is the *exponential of a smooth harmonic of the corrected log metric*, not the missing unsmeared integral of exp(λ(x)/4). The base geometry has a concrete accessible test and a concrete remaining composite-operator gap.

**Native boundary.** ALGowdyLongitudinalMetricPower verifies the actual finite ordered chiral pair-count polynomial for every integer mode, opposite/same-sign scalar partial-fraction identities and the imaginary primitive cancellation. The continuum operator domain, harmonic Virasoro representation and normalized probability law are analytic; the ordinary oscillator commutators, Gaussian state and normalization have been specified.
