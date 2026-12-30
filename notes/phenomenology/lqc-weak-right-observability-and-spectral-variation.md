[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All weak right traces are stably observable in a shrinking scalar-clock window

Model and zero equation are those of [the complete weak trace](lqc-complete-weak-right-volume-trace.md): the full original orientation-even LQC volume lattice, τ=exp(aφ)>0, Ψ(φ)=τ^(-1/2)u(τ), H_τ=D²+τ^-2 B, D=dN. Put b>0 so that 0≤B≤b D² as true forms, e.g. b=(4c²/a²+1/4)/d². Let h=(h₊,h₋)∈K⊕K be the two complete weak traces with H=∥h₊∥²+∥h₋∥². This strengthens the former state-by-state asymptotics: **the scalar tail's total norm converges in operator norm on all weak traces**, and even any finite nonzero observation interval gives a stable position-only reconstruction.

## A uniform total-mass estimate

Let R_τ=H_τ^-1 and P=〈u',R_τu'〉, U=∥u∥², J=U+P, Kmix=Re〈u,R_τu'〉, X=Re〈u,R_τ'u'〉. Weak energy approximation from the preceding note justifies the integrated identities on X₀. Since 0≤R'≤2b τ^-3 R and R≤d^-2,

    0≤J'≤2bτ^-3 J,        Kmix'=J−2U+X,
    |Kmix|≤√(UP)/d≤J/(2d),     |X|≤(2b/(d τ³))√(UP)≤bJ/(d τ³).

True weak scattering plus the uniform relative form comparison between R_τ and D^-2 gives J(∞)=2H. In particular J(τ)≥exp(−b/τ²)J(∞). Integrate 2U=J+X−Kmix' with weight T/τ² on [T,∞). The J(∞)−J term costs at most J(∞)b/(3T²); the X term at most J(∞)b/(4dT³). The derivative contributes one finite endpoint and a derivative of the weight, together at most J(∞)/(dT). Therefore

    |T∫_T^∞∥u(τ)∥²dτ/τ² − H|
       ≤ H [1/(dT)+b/(3T²)+b/(4dT³)].

The RHS is independent of the number of excited volume channels and of any volume moments. Equivalently the Gram operator of the original scalar-tail embedding h↦√(aT) Ψ|_{φ≥log(T)/a} tends to the identity on K⊕K in operator norm at rate O(T^-1). This *total scalar mass* statement does not promise the same uniform rate in trace norm for every density matrix (there can be unresolved high-frequency phases).

## Arbitrarily short intervals, both signs, no momentum data

Take any Δ>0 and choose a piecewise linear hat z supported on [T,T+Δ], equal to 1 on its middle half with |z'|≤4/Δ. Integrate z²P=z²U+(z²Kmix)'−2zz'Kmix−z²X. Young bounds on each of the last two terms absorb at most one quarter of ∫z²P, leaving 4d^-2∫z'²U and 4b²d^-2T^-6∫z²U, respectively. In conjunction with J≥exp(−b/T²)2H, this yields for all weak right solutions

    exp(−b/T²) H /[3+128/(d²Δ²)+8b²/(d²T⁶)]
       ≤ (1/Δ)∫_T^{T+Δ}∥u(τ)∥²dτ ≤2H.

In terms of *actual* scalar data the numerator integral is a∫ exp(2aφ)∥Ψ(φ)∥²dφ over a clock interval of length a^-1 log(1+Δ/T). At a fixed Δ>0, this shrinks as Δ/(aT) yet the lower bound stays uniformly positive for arbitrarily large T, every volume channel, and both signs of the weak trace. Knowing the full complex position waveform in that interval determines all trace amplitudes stably: the bounded observation map O into the waveform Hilbert space has O*O≥cI, so (O*O)^(-1)O* is a bounded left inverse and its image is closed. This is *not* recovery of complex phases from position probabilities alone. No finite end boundary condition was inserted into the dynamics. An arbitrarily smaller Δ costs stability, as the explicit Δ² scaling of the short-time lower bound indicates.

## Vary the actual constraint energy at fixed right-end traces

To see which nearby spectral information this measures, let u_E^h have the **same** incoming/outgoing weak data h but solve CΨ=EΨ. This adds +(E/a²)τ^-2 to H_τ in the scalar equation. With U₀(t,s) the true zero-energy clock Cauchy propagator, the backward Volterra equation for Cauchy pairs is

    Y_E(t)=Y₀(t)+(E/a²)∫_t^∞ U₀(t,s)(0,s^-2 u_E(s))ds.

Cauchy propagators are uniformly bounded on X₀ and X₁ for t,s≥T>0. On X₀ the Volterra iterates satisfy the factorial norm bound (C_T |E|/(a²t))^k/k!, hence the fixed-trace solution is entire in the spectral parameter in bounded X₀ on the tail. Crucially its derivative Ydot=∂_E Y_E at E=0 belongs to X₁ and is O(1/t) uniformly for ∥h∥≤1: the source is K-valued despite the original derivative u' being only K_-1, and the forcing vector (0,s^-2 u) lies in the *strong* energy X₁ at integrable cost.

Thus the following pairing with the differentiated Cauchy data is well-defined even for the roughest h,g∈K⊕K:

    W_T(h,g)=〈u₀^h(T), udot₀^g{}'(T)〉 − 〈u₀^h{}'(T), udot₀^g(T)〉_(K_-1,K_1)
            =(1/a²)∫_T^∞ 〈u₀^h(τ),u₀^g(τ)〉dτ/τ².

Differentiate the mixed Wronskian: the H terms cancel and the surviving derivative is −〈u₀^h,u₀^g〉/(a²τ²). It vanishes at infinity because the fixed-trace derivative is O(1/τ) in X₁ and the original wave is bounded in X₀. The sign, normalization, and positivity then follow as written, first on smooth cores and by density on all weak traces. Combining with the first estimate gives ∥a²T W_T−I∥≤1/(dT)+b/(3T²)+b/(4dT³). This positive near-zero **spectral variation** is meaningful on all X₀ precisely because varying the constraint energy gains one degree of volume regularity. It does not contradict the half-derivative threshold for a Wronskian between *two arbitrary rough solutions*. Nor is this a proof of a spectral density from both endpoints of the whole-line physical constraint.

The targeted Lean 4.37.1 leaf `LQCExponentialWeakClockObservability.lean` checks the true cutoff derivative, two Young absorptions, constants of the finite-interval positive bound, integrated virial coefficients and the spectral Wronskian sign. The operator norm, Volterra, observation-map and Hilbert duality arguments are analytic.
