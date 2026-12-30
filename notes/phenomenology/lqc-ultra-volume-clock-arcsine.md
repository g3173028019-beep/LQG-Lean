[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Ultra-high volume: the true signed scalar-clock packet approaches a continuous spreading law

In the [preceding Bessel ladder](lqc-joint-late-clock-volume-bessel-ladder.md) the product j/T² stayed bounded. If instead j/T²→∞, the probability of any *fixed* finite offset goes to zero, though the **relative** geometric volume N/j still tends to one in probability. The surviving physical distribution has width j/T² and a universal angle law, with no upper bound such as j≪T³. For the same actual prepared sharp-incoming-volume j and reflection preserving that volume, let τ∈[T,RT], R>1 fixed. Conditional on that scalar clock window,

    (N−j)/(j/T²)  ⇒  β X² cos Θ,
    X uniform on [1/R,1],   Θ uniform on [0,2π], independent,
    β=c²/q.

This is a mixture of ordinary arcsine probability laws, supported on [−β,β]; the limit has no atoms. Its variance is β²(1−R⁻⁵)/[10(1−R⁻¹)]. This is the variance of the limit law, not a claim that a tail-uniform second moment bound for the exact sequence follows from weak convergence. The statement is conditional on the selected finite-clock joint measurement and diagonal-on-j reflection; it is not a new homogeneous cosmological model.

## The exact characteristic phases stay usable at arbitrarily large j

The previous proof established an approximation O(1/T) in the **normalized original volume K norm**, uniformly in every j and E in a bounded positive band, by the two true chiral waves exp(ij Q_σ(τ,b)), odd-combined and divided by √j. This step used the exact first-order transports and weak forcing, not the Taylor expansion of their high-frequency exponential. We retain these exact Q throughout. Their derivatives satisfy

    ∂_b Q_σ=1+β τ⁻² cos b+O_C¹(τ⁻³),   ∂_τ Q_σ=σ d+O(τ⁻²),
    ∂_τ² Q_σ=O(τ⁻²).

The last two follow from the transport equation and its spatial derivative. Higher common phases at large j may be order one or much larger; replacing jQ by an asymptotic polynomial before measuring could give a wrong answer.

Write F_σ=exp(ij Q_σ). For its Fourier sequence \hat F_σ(k), Parseval applied to (−i∂b−j)F_σ gives

    Σ_{k∈ℤ}(k−j)²|F̂_σ(k)|²=j²∫|∂b Q_σ−1|² db/(2π)≤C j²/T⁴.

It follows that the *actual* sine alias at negative Fourier indices costs O(T⁻²) in amplitude norm for this measurement: at k<0, |k|/j and 1 are each bounded by ((k−j)/j)². On k≥0, |√(k/j)−1|≤|k−j|/j, so removing the extra √(k/j) weight of the original orthonormal volume basis likewise costs O(T⁻²). These estimates also apply to a sum of the two chiral signs with bounded coefficients. Together with the O(T⁻¹) genuine weak error, the full conditional volume probability can thus be tested by the ordinary two-sided Fourier spectral distribution of g₊ F₊+g₋ F₋, with an error tending to zero. No high-volume or negative-frequency cutoff was inserted into the coupled constraint.

## Measure increments rather than a huge absolute phase

At Fourier argument t for the *rescaled* centered volume use angle shift θ=t T²/j→0. The characteristic function of each free-sign contribution is the periodic correlation of F_σ(b+θ) with F_σ(b) times exp(−ijθ). Uniformly in u=τ/T∈[1,R],

    j[Q_σ(τ,b+θ)−Q_σ(τ,b)−θ]
           = t β u⁻² cos b + O_t(1/T+T²/j).

Indeed the remainder in the phase **difference** costs O(j|θ|τ⁻³)=O_t(T⁻¹) by the C¹ expansion, and the quadratic sine increment costs O(jθ²τ⁻²)=O_t(T²/j). Thus the positive self-correlation tends to the angular mean J₀(tβ/u²), without any condition on j/T³. In opposite-sign correlations the derivative of j[Q_+(τ,b+θ)−Q_−(τ,b)] has magnitude ≥jd for large T; its second derivative is O(j/T²). An integration by parts in the original τ⁻²-weighted clock window kills these terms by O(1/(jT)) relative to the mean. This also shows why the standing-wave phase cannot affect the leading mixed distribution for the stated clock protocol.

The total normalized characteristic function therefore tends to (1−R⁻¹)⁻¹∫_1^R J₀(tβ/u²)du/u². Since J₀ is the characteristic function of cos Θ for uniform circular Θ, this is exactly the law above after X=1/u. Lévy continuity gives weak convergence of the true distributions. All estimates before the characteristic-function limit were uniform in the chosen sufficiently narrow positive constraint-energy packet; no opaque exchange between an auxiliary zero eigenstate and a large volume state occurs.

As consequences, the fraction with |N−j|>δ j/T² has a nonzero limit when 0≤δ<β (strict positivity for δ>0 in that range, and limit one at δ=0) and tends to zero for δ≥β. Tightness of this rescaled random variable implies N/j→1 in probability. Together the fixed-volume, bounded-j/T² Bessel and divergent-j/T² mixed-arcsine regimes explain how a semiclassically sharp **relative** volume can simultaneously occupy a diverging number of genuine neighboring volume levels.

Lean 4.37.1 `LQCExponentialUltraVolumeArcsine.lean` certifies the true wrong-sign and square-root volume-weight inequalities, the uniform phase-increment scaling, the opposite-sign nonstationarity and the limiting squared readout. The clock propagator, normalized Fourier correlation, positive spectral packet and weak probability convergence are analytic.
