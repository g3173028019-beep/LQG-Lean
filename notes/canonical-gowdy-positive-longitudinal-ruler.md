[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Positive longitudinal geometric-mean ruler at two regular Gowdy clocks

## What is being measured

Use canonical polarized vacuum Gowdy T³ in areal gauge with circle period 2π, one real radiative gravitational polarization P (not a matter probe), homogeneous mode fixed and no homogeneous momentum. The residual translation constraint is imposed. The gauge-invariant integrated remaining Einstein constraint is X = Wick[Λ̄(T)−Λ̄(t)], 0<t<T<∞, in the outgoing Hankel vacuum normal to the preferred unitary representation of [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006). Define the positive spectral observable

    Y = exp[(X−log(T/t))/4].

Its classical counterpart is the ratio of the spatial geometric means of the longitudinal length coefficient at the two clocks; this is neither a local metric nor the arithmetic mean of physical interval lengths. The definition exponentiates the integrated constraint with its specified subtraction; it does not multiply two noncommuting equal-time metric operators. This experiment neither takes the singular limit t→0 nor changes the angular period. The earlier continuum-gowdy-anchored-metric note concerned a moving lower endpoint and a centered limiting law, not the following fixed-clock tail or metrological obstruction.

## Exact fixed-clock upper tail, with a genuine circle resonance

Set Δ=T−t, d=πgℏ/4, c=2gℏΔ/π. For u=H₀⁽²⁾ and v=H₁⁽²⁾ put F=x²(u²+v²)−xuv and G=x²(|u|²+|v|²)−x Re(u conj v). Write Aₙ=d[G(nT)−G(nt)], Bₙ=d[F(nT)−F(nt)], Dₙ=√(Aₙ²−|Bₙ|²), Jₙ=2Dₙ/π, qₙ=|Bₙ|²/(Aₙ+Dₙ)². Nonzero Wronskian and positivity of the time-integrated energy give Aₙ>|Bₙ|. The physical vacuum law obtained by combining both real angular modes is exactly X = Σ Jₙ(Kₙ−μₙ) with independent geometric Kₙ of laws (1−qₙ)qₙᵏ, μₙ=qₙ/(1−qₙ). Both the readout and the reference vector are physical under angular translations.

Keeping the first *noncancelling* term of the [Hankel asymptotic series](https://dlmf.nist.gov/10.17), write w=√(2/(πx)) exp[−i(x−π/4)]. The factors multiplying w and iw respectively are 1+i/(8x)−9/(128x²)+O(x⁻³), and 1−3i/(8x)+15/(128x²)+O(x⁻³). Consequently (u²+v²)/w²=i/x−1/(4x²)+O(x⁻³), xuv/w²=ix+1/4+O(x⁻¹), and

    F(x)=−i exp(−2ix)/(πx)+O(x⁻²),   G(x)=4x/π+O(x⁻¹),
    Jₙ=c n+O(n⁻¹),
    qₙ=[t⁻²+T⁻²−2 cos(2nΔ)/(tT)]/(64 Δ² n⁴)+O(n⁻⁵).

The numerator is uniformly bounded below by (1/t−1/T)²>0. A short independent Hankel evaluation in units gℏ=1 at t=0.7,T=1.4,n=1000 gives n⁴qₙ=0.05475038 against the leading expression 0.05478237; Jₙ/n=0.445633897 against 0.445633841. At T=t+π the corresponding numbers are 0.002160726 vs 0.002160734 and 2.00000009 vs 2.

The geometric generating function writes X as a positive compound Poisson sum minus its finite center H=Σ Jₙ μₙ. The jump measure has atoms qₙᵐ/m at mJₙ, m≥1. The m≥2 contribution to its tail is O(R⁻⁷): Jₙ≤C n, qₙ≤C n⁻⁴, sup qₙ=q*<1, so sum n^(−8) over n>R/(Cm) and then use the finite sum of m⁷(q*)^(m−2)/m. For m=1, replacing Jₙ>R by n>R/c changes the sum by O(R⁻⁴), and the O(n⁻⁵) term contributes the same error. Abel summation of n^(−4) cos(2nΔ) gives O(R⁻⁴) unless Δ∈πℤ, where cos=1 at every n. Thus the positive jump tail is asymptotic to C/R³ where

    C=(gℏ)³ Δ [t⁻²+T⁻²−2·1_{Δ∈πℤ}/(tT)]/(24π³)>0.

The compound Poisson law has this very same leading tail, not just a bound with a different constant. For k fixed, positivity and the usual one-large-jump argument for regular variation give the k-fold jump tail k times the one-jump tail: lower bound via the maximum; for the upper bound split at jumps >(1−ε)R, otherwise two jumps must be >εR/k. Then send ε→0. Dominate the Poisson k sum by k Pr(Z>R/k)≤C'k⁴ R⁻³ using the normalized one-jump Z; H is finite and does not change the coefficient. In particular:

    Pr(X>R) ∼ C/R³,
    Pr(Y>y) ∼ C/[4 log(y (T/t)^(1/4))]³.

X is lower bounded and has vacuum absolute moments of orders p<3, none of orders p≥3. The vacuum is in Dom(|X|ˢ) precisely for s<3/2 for nonnegative s. Y is an almost surely finite positive spectral variable, with dense operator domain, but in this vacuum **all** of its strictly positive moments are infinite; all negative moments are finite. The vacuum is therefore not in the form domain of Yᵖ for p>0. Changing the logarithmic subtraction by a finite constant cannot remove the tail. Excited normal states have not been given this same tail: a nonzero spectral projection to a bounded X interval, normalized, yields a physical state with finite ruler moments.

## Which detector is actually sufficient?

At a finite Fourier cutoff n≤N with unrestricted Fock occupations, the first diverging vacuum moment exponent is

    p*(N)=4 min_{n≤N, qₙ>0} [−log qₙ]/Jₙ
         ∼ 16 log N/(c N).

Thus at equality even one mode's geometric occupation sum diverges; if every qₙ vanishes the minimum on that finite set is +∞. The uniform two-sided n⁻⁴ bounds and Jₙ/(cn)→1 justify using (log N)/N for the minimum; there is no monotonicity assumption on qₙ. For each fixed p>0 some finite angular cutoff already destroys that moment. Truncating occupation numbers as well would instead produce a bounded matrix and conceal the issue.

A physically distinct, explicitly resolved detector filters P by a common real multiplier √wₙ for the sine/cosine components, 0≤wₙ≤1, *before* integrating its quadratic metric constraint. Linearity of the radiative equation makes this the classical geometric-mean ruler reconstructed from the filtered radiative solution. It is not a canonical transformation of the entire Fock theory. The change defines X_w=Σ wₙ Jₙ(Kₙ−μₙ). For u=p/4, apart from the deterministic clock factor its positive moment has logarithm

    Σ[−u wₙJₙ μₙ + log(1−qₙ) − log(1−qₙ exp(u wₙJₙ))].

One must have qₙ exp(u wₙJₙ)<1 for every n and convergence of the sum. These tests are necessary as well as sufficient by monotone convergence for the uncentered nonnegative sum and the finite deterministic compensator. Some positive moment exists iff limsup nwₙ/log n < ∞: if bounded, take small u to give qₙ exp(u wₙJₙ)≤C n^(−4+ε), handling the finite low modes separately. If unbounded, even the individual-mode condition fails on a subsequence for every u>0. For wₙ=a log(n+1)/n eventually, the infinite tail test sharpens to uac<3; equality has a divergent harmonic sum by the uniform positive lower bound. Here the low modes can further reduce the maximal allowed u. For wₙ=o(log n/n), the *tail* works at every fixed u, but low modes still matter. In particular prefiltering by a fixed nontrivial spatial top hat gives wₙ=O(n⁻²) and permits some positive moment, whereas normalized convolution only *after* squaring leaves the measured spatial mean (zero Fourier mode) unchanged.

Lean core: exact Hankel coefficient cancellation, phase-envelope identity at all rational points of the circle, arbitrary finite occupation geometric generating series and normalization factors. The Hankel remainder, physical spectral realization, compound Poisson law, exact tail and measurement-domain criteria above are analytic. No claim about non-reduced graph Hamiltonians, four-dimensional interacting LQG, a literature refutation or uniqueness of a quantum metric prescription.
