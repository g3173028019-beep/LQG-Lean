[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Extended AOS: exact nonperturbative c-sector Wheeler–DeWitt scattering phase

Primary source arXiv:2306.06090, Eqs.(3.12)–(3.15), https://arxiv.org/pdf/2306.06090. The previous packet established the full original c Jacobi operator at positive ε̃_c=2, its unitary Bergman boost and exact cyclic density w(λ)=λ/[2 sinh(πλ/2)]. Here derive the two actual logarithmic WDW carrier channels, their exact connection phase, and its mass dependence in the same original polymer eigenstates. This is an exact geometric-sector spectral scattering map, not a black hole emission process or a chosen full spacetime time-evolution clock.

## 1. Exact generating function of the actual generalized states

In the real Jacobi gauge e'_n=(-i)^n e_n let x=λ/2 and p_n=P_n(x)/sqrt(n+1), where P_0=1,P_-1=0 and

    (n+1)P_(n+1)=2x P_n−(n+1)P_(n−1).

Multiplying by t^n and summing for small |t| gives the exact differential equation of the generating function F(t)=Σ P_n t^n:

    (1+t²)F'=(2x−2t)F,    F(0)=1.

Its analytic solution for |t|<1 is

    F(t)=(1−it)^(-1+ix)(1+it)^(-1−ix),

with the complex powers defined by the analytic logarithms near t=0. The source δ(λ−λ') normalized coefficient in original basis is exactly

    e_λ(n)=(-i)^n √w(λ) P_n(x)/sqrt(n+1).

This follows from the cyclic spectral theorem already proved; hence the normalization used in the asymptotics is not fixed by an informal continuum overlap.

## 2. Rigorous two-branch coefficient asymptotic

At t=-i the first factor is singular, the second analytic with value 2^(-1−ix). At t=+i the second is singular, the first analytic with value 2^(-1+ix). Expanding each analytic factor to first order at its own singularity, subtract the two leading singular functions from F. The resulting boundary values on the unit circle are bounded near both singularities (local remaining exponent has real part zero), analytic elsewhere, and their radial boundary limit exists in L¹: near a singular point the nonzero remainder factor is bounded by const·|1±it|, cancelling the real part -1, and branch phases remain bounded along radial approaches for each fixed real x. Away from either singularity ordinary dominated convergence holds. Their Fourier coefficients therefore tend to zero by Riemann–Lebesgue. The two explicit leading singular functions have exact binomial coefficients, whose ratios of gamma functions give n^{∓ix}(1+O(1/n)). Consequently

    P_n(x)= i^n 2^(-1−ix) n^(-ix)/Γ(1−ix)
           +(-i)^n 2^(-1+ix) n^(ix)/Γ(1+ix)+o(1).

This proves the actual leading discrete asymptotic, including its interlaced carriers; no assumption that the whole sequence is sampled from a smooth function is made. The convergence can also be taken uniformly for x in compact real intervals: the boundary remainders depend continuously in L¹ by bounded dominated convergence on compact x, whose compact image is uniformly subject to Riemann–Lebesgue; the gamma asymptotic is uniform there.

In the original gauge, and with physical source label μ̃_c=2(n+1), the result becomes

    e_λ(n) =
      √(w(λ)/2) μ̃_c^(-1/2)
      [ μ̃_c^(-ix)/Γ(1−ix)
        +(-1)^n μ̃_c^(ix)/Γ(1+ix) ] + o(n^-1/2).

The factor 2^{±ix} from generating-function branches exactly converts the lattice n to the source μ̃ coordinate; there is no residual arbitrary log-origin shift under that fixed convention. Since |Γ(1+ix)|²=π x/sinh(π x) and w(2x)=x/sinh(π x), each WDW carrier has equal flux-normalized leading amplitude magnitude

    √(w(λ)/2)/|Γ(1+ix)|=1/√(2π),

including x=0 by continuity. This matches source Eq.(3.14)–(3.15) contribution magnitude at ω_c=1/4; the two complementary parity channels must retain the distinct relative signs seen directly in the exact coefficients. At x=0 the odd cancellation is exact and the two log plane waves cease to be distinct, so scattering direction is only defined by the nonzero-mass limit.

## 3. Exact physical mass-channel connection and phase derivative

With incoming carrier μ̃_c^(-ix) and outgoing carrier (-1)^n μ̃_c^(ix) by convention, the actual outgoing to incoming coefficient ratio in that same source label is

    S_c(λ)=Γ(1−iλ/2)/Γ(1+iλ/2).

The gamma conjugation identity gives |S_c|=1. The opposite designation of incoming/outgoing inverts S_c and all signed phase derivatives. Thus the spectral channel map is exactly unitary on any L² mass-profile space using the same positive measure on both channels, and on the discrete joint group-averaged shell Hilbert space of the preceding packet by evaluating S_c at each physical λ=L0m. In a finite-multiplicity shell the factor is scalar, so it commutes with the positive matrix rigging weight. It is not necessary to extrapolate WDW dynamics through the small triad region: this phase was computed from the full original polymer operator including its lower endpoint.

The exact unwrapped phase derivative is

    d arg S_c / dλ = −Re ψ(1+iλ/2),

where ψ is the digamma function. In particular its λ→0 limit is +Euler's constant. As |λ|→∞, the standard Stirling expansion of the logarithmic gamma derivative gives Re ψ(1+ix)=log|x|+1/(12x²)+O(x^-4); this can be obtained directly by ψ(1+ix)=ψ(ix)+1/(ix) and the usual ψ(z)=log z−1/(2z)−1/(12 z²)+O(z^-4) along the imaginary ray. Hence

    d arg S_c / dλ = −log(|λ|/2)−1/(3λ²)+O(λ^-4).

For the mass parameter m=λ/L0 the derivative is L0 times this expression. If a wavepacket is prepared in either logarithmic branch and interpreted with a Fourier variable conjugate to λ, the derivative is its signed group shift in that variable. The leading log and finite quantum correction follow from the exact connection; calling the shift a spacetime clock delay would require defining the relational clock and matching lapse, which is not done here. The c-sector phase and mass-shell scattering map are therefore a rigorous physical-spectrum input with a precise limitation, not a prediction about black-to-white hole elapsed proper time.

Lean boundary: AOSCMassScatteringPhase.lean verifies the exact finite parity channel norm and complex quotient numerator identities. The generating function solution, discrete coefficient asymptotics, gamma phase and derivative expansion, and spectral unitary connection are analytic statements separate from finite kernel verification.
