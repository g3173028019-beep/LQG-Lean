[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Nonlinear quantum geometry really refocuses, but only a clock-matched readout keeps its visibility

**Question.** Two null fronts meeting on the compact circle gave a state-independent linear-response echo. Does an actual *positive* gravitational length excitation at one areal clock return to the geometry excitation at a second clock? This is an overlap of physical vectors, not the scalar Weyl commutator of the preceding note and not an equal-time chaos calculation. Even at an exact winding the same ordinary-length readout at two times can become orthogonal. A calibrated positive readout restores a strictly positive, exactly computable quantum visibility, with a universal line shape on a time window of size inverse angular resolution.

## A family of normalized and genuinely physical states

Use the same compact polarized vacuum Gowdy, marked Killing generator, no homogeneous oscillator, and outgoing Hankel vacuum normal to [the unitary physical representation](https://arxiv.org/abs/gr-qc/0603006). For n≥1 let
    z_{t,n}=λ_t √(gℏ/4) H₀⁽²⁾(nt),       b_t=λ_t² gℏ/(2πt).
Start with λ_s=1/2; the ordinary positive y-cycle length is 2π√s exp(P(s,x)/2). At each finite angular cutoff N define the positive, mean-one Wick response of that metric pattern and its normalized pulse vector by

    A_{t,N}=(1/(2π))∫ :exp(λ_t P_N(t,x)): dx ,
    Ψ_{t,N}=A_{t,N}Ω / ||A_{t,N}Ω||.

The deterministic prefactor 2π√t cancels on normalization. These vectors exist at every finite Fourier cutoff (arbitrary occupation, finite Gaussian exponential vector). They satisfy the actual global spatial-momentum constraint by the spatial average. A nondefault λ_t is a specified prefilter/recalibration of the *log* of the very same marked positive length, with its own Wick counterterm. It is not the pointwise power of an already singular limiting measure. In the subcritical range b_t<2 this is a positive finite-mean measure; the underlying smeared P can in fact be recovered from the ordinary spatially resolved length by the existing matched covariance application of [Vihko](https://arxiv.org/abs/2408.17219), provided the ordinary length itself is subcritical. In the example below both ordinary lengths and the calibrated target are subcritical.

With Δ=t−s, define K_{ts,N}(r)=Σ_{n≤N} z_{t,n} conj(z_{s,n})cos(nr). The exact true gravitational vacuum overlap is

    ⟨Ψ_{t,N},Ψ_{s,N}⟩ =
      I_{ts,N}/√(I_{tt,N}I_{ss,N}),
    I_{ts,N}=(1/(2π)) ∫ exp K_{ts,N}(r) dr .

This is the ordered Gaussian matrix element, generally complex, not a classical joint probability of two noncommuting length measurements. Since these are physical pure states, its squared modulus is an ordinary fidelity. For b_t≥1 the individual cutoff vectors are important: Ω is not in the operator domain of the limiting total length, despite its finite positive quadratic form in the whole b_t<2 regime. Normalized pulses then escape weakly to zero as N→∞: a finite-mode finite-particle bra has constant matrix element against the unnormalized numerator once the cutoff passes its modes (other normal-ordered vacuum factors have expectation one), whereas ||A_{t,N}Ω||→∞. Extend by density. No zero vector is called a limiting normalized physical excitation.

## Exact winding, ordinary length and frequency-dependent diffraction

The actual Hankel asymptotics give, uniformly for clocks in compact positive intervals,

    z_{t,n} conj(z_{s,n}) = b e^(−inΔ)/n + O(n⁻²),  b=√(b_t b_s)

for positive real λ's. Let R_{ts}(r) be the continuous remainder after this leading Fourier series, defined by the uniformly absolutely convergent coefficient difference. At Δ∉πℤ the two chiral singularities r=±Δ are separated; each has real singular exponent b/2<1 in the subcritical regime. Indeed the finite partial-harmonic-sum upper bound is a constant times the product of the two chord distances raised to −b/2, with distances truncated below at 1/N. This gives an integrable majorant independent of N and in particular I_{ts,N}=O(1).

At Δ=mπ, m≥1 integer, r₀=mπ modulo 2π, χₙ=(−1)^(mn): both fronts refocus. If b>1,

    I_{ts,N} ∼ exp(R_{ts}(r₀)) C(b) N^(b−1),
    C(b)= e^(bγ_E)/(2π) ∫_ℝ exp[b∫₀¹(cos(vu)−1)dv/v]du >0.

At b=1 the growth is exp(R_{ts}(r₀)) (log N)/π. The same formula at equal clocks gives I_{tt,N} with b_t, r₀=0. For the power asymptotic set r=r₀+u/N, subtract b log N, use the harmonic number constant γ_E and a Riemann sum, with domination by C(1+|u|)^(−b). For b=1, the annulus C/N<|r−r₀|<ε gives the logarithmic coefficient by the uniform Dirichlet tail error O(1/(N|r−r₀|)); the omitted center contributes O(1) for fixed C, continuity of R controls the remaining relative error. None of these arguments invokes asymptotic independence of two geometric operators.

In the heavy but mean-preserving band 1<b_s,b_t<2 an ordinary uncalibrated length, λ_t=λ_s=1/2, therefore has

    |⟨Ψ_{t,N},Ψ_{s,N}⟩| ∼
    exp(Re R_{ts}(r₀)−(R_{tt}(0)+R_{ss}(0))/2)
    C(b)/√(C(b_t)C(b_s))  N^(−(√b_s−√b_t)²/2).

This is a strictly negative power at distinct clocks. At nonrefocusing times its decay is at least O(N^(1−(b_s+b_t)/2)), faster. The exponent is a consequence of the *actual* cosmological oscillator amplitudes ∝t^(−1/2); coalescence of two null signals alone cannot guarantee quantum-state visibility. The exact-winding heavy regime requires that the clocks and chosen coupling actually fit it, not that every quantum Gowdy solution does.

## Clock-matching restores a nonzero geometric pulse echo

Use λ_t=λ_s√(t/s), so b_t=b_s=b; choose 1<b<2 and an exact noninitial return Δ=mπ. Then the positive determinant factors cancel. The exact limiting *complex amplitude* is

    V_{ts} = exp[−(1/2)Σ_{n≥1}|z_{t,n}−χₙ z_{s,n}|²
                 +i Σ_{n≥1} Im(χₙ z_{t,n}conj(z_{s,n}))].

At the winding the leading n^(−1/2) amplitudes and phases match. Each complex amplitude difference is O(n^(−3/2)); the imaginary summand is O(n⁻²). Hence 0<|V_{ts}|<1: strict inequality from the nonzero next Hankel phase correction (1/t−1/s)/(8n) when t≠s. These sums use *all* frequencies and give the finite residual loss, not an undetermined low-mode constant. The same nonzero exact-winding amplitude holds at b=1 with both norms growing logarithmically rather than as a power. At no stage are the unbounded infinite-cutoff lengths applied to Ω. The finite-N normalized states form an operationally specified family in the same pre-existing physical Hilbert space.

## Universal profile of the return peak (1<b<2)

Set T=s+mπ and t_N=T+ζ/N for fixed real detuning ζ, keeping λ_{t_N} clock matched. Let a=b/2 and let ν_a be the law of the sum of points of a Poisson random measure on (0,1) of intensity a dv/v. Its total sum is finite a.s. since its expectation is a. Its characteristic function in the minus convention is

    φ_a(y)=exp[a∫₀¹(e^(−iyv)−1)dv/v].

Its modulus decays as a positive constant times |y|^(−a): set w=|y|v and use convergence of ∫₁^∞ cos(w)dw/w. Thus φ_a lies in L² exactly when a>1/2. For the stated heavy band ν_a has an L² density f_a by Plancherel. The full normalized, complex limiting echo is

    lim_N ⟨Ψ_{t_N,N},Ψ_{s,N}⟩ = V_{Ts} D_b(ζ),
    D_b(ζ)= [∫₀^∞ f_a(x)² e^(−2i ζ x) dx]/[∫₀^∞ f_a(x)² dx].

To prove it, use the same rescaled angular variable u. The local integrand for the numerator, after the constant factors, is
    exp[b∫₀¹(e^(−ivζ)cos(vu)−1)dv/v] = φ_a(ζ−u)φ_a(ζ+u).
Uniformly convergent Hankel remainders tend to R_{Ts}(r₀). For fixed ζ the real part of the truncated integral is bounded above, after exponentiation, by C_ζ(1+|u−ζ|)^(−a)(1+|u+ζ|)^(−a), integrable since 2a>1. Therefore one can integrate the scaling limit over ℝ. Plancherel for the two shifted opposite Fourier arguments yields precisely the Fourier transform of the *squared* density, divided by its value at 0. It is a squared density rather than the original single-chiral Poisson density: spatial averaging fixes equality of the two chiral total angular momenta, but the time phases add twice their common magnitude.

D_b(0)=1; |D_b(ζ)|<1 at each ζ≠0 since an absolutely continuous, nonzero probability law cannot be supported on one phase lattice. D_b(ζ)→0 as |ζ|→∞ by Riemann–Lebesgue (after the fixed-detuning scaling limit, not a claimed uniform estimate for every double sequence). Thus pulse visibility, not just phase, resolves an inverse-angular-cutoff clock window. This exact profile is independent of the finite-frequency details only after dividing by the model-specific V_{Ts}. General regulators need not share its shape.

An independent short FFT/angular quadrature of the exact Hankel formula at s=2π,T=3π,gℏ=144π²/5 gives b_s=9/5, b_T=6/5 for the ordinary length. At N=128,512,2048 ordinary return moduli are 0.79718, 0.75065, 0.70901. Clock-matched return moduli are 0.999953, 0.999953, 0.999954; detune the calibrated target by 1/N and they become 0.63226, 0.63412, 0.63461. These demonstrate the sharp difference without treating a numerical fit as proof.

**Formal boundary.** GowdyKillingLengthRefocus covers the exact complex overlap square deficit at either winding sign, phase reversal, the finite occupation angular projection with doubled time weight, and the mismatch exponent in finite algebra. The continuum Fock pulse construction, Hankel/Wick estimates and Fourier–Poisson profile proof above are analytic. This is one exact reduced gravitational sector with a specified vacuum and angular regulator, not a universal LQG matter echo or an assertion about the continuum metric acting strongly on every vector.
