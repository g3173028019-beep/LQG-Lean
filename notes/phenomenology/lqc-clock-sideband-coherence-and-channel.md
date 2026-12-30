[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The geometric coupling preserves twin-sideband coherence even after clock averaging

The [crossover Bessel probabilities](lqc-joint-late-clock-volume-bessel-ladder.md) are the diagonal of a stronger conclusion in the **original volume Hilbert space**, valid for actual Hilbert-space packets. Take j/T²→s∈(0,∞), reflection preserving the prepared e_j, R>1 fixed. Translate e_{j+ℓ} to e_ℓ of ℓ²(ℤ), padding the unphysical negative end by zero. The *entire* normalized reduced volume density, conditional on T≤τ≤RT with the precise scalar time within the interval left unrecorded, converges in trace norm to

    M_{s,R}=E_X |v(βsX²)><v(βsX²)|,
    v(z)_ℓ=J_ℓ(z),     X uniform in [1/R,1],       β=c²/q.

Each v has norm one by Fourier Parseval. The earlier actual-wave comparison was in the amplitude norm, so it controls rank-one densities in trace norm as well as diagonals. In the standing two-sign interference term, derivatives of the trace-class Bessel projector with respect to z are uniformly bounded: in Fourier space differentiate exp(i z sin b), which has L² derivative norm ≤1. Integration by parts against the fast common phase therefore works in trace norm. This proves the stated convergence, uniform over a fixed sufficiently narrow positive constraint-energy band, without inferring coherence from a list of separate probabilities.

## Bright/dark measurement and rank

For every ℓ≥1, J_{−ℓ}(z)=(−1)^ℓJ_ℓ(z) at **every** clock. Therefore the two actual offset channels (+ℓ,−ℓ) give a limiting 2×2 block with diagonal π_s(ℓ)>0 and both off-diagonal entries (−1)^ℓπ_s(ℓ). Conditional on landing in this pair, its limiting state is exactly the pure superposition

    (|+ℓ>+(−1)^ℓ|−ℓ>)/√2.

The opposite combination is dark. For example, at the nearest neighbors the *symmetric* measurement is dark while the antisymmetric one has probability 2π_s(1). One may test this by a coherent projection on the two geometric volume eigenstates, not by the separate volume counts alone. This does not change their previously stated ordinary count probabilities.

Nevertheless the full M_{s,R} is mixed and has infinite rank for s>0. In the circular Fourier representation v(z) corresponds to exp(i z sin b), so the closed supporting subspace consists exactly of wavefunctions depending only on sin b, equivalently v_{−ℓ}=(−1)^ℓv_ℓ. To prove equality, orthogonality within this subspace to every exp(i z sin b) for z in the nondegenerate interval transforms to the Fourier transform of a finite arcsine-weighted measure on [−1,1] vanishing throughout that interval. The transform is entire, so all its moments vanish; by polynomial density the function is zero. A vector in the kernel of M has those overlaps zero for a.e. clock, hence for every z in the interval by continuity. No hard truncation in volume or in Bessel order has been used.

The exact limiting purity is E_{X,Y} J₀(βs(X²−Y²))² for independent uniform X,Y. It is <1 when s>0 and R>1, because a nonconstant phase exp(i z sin b) has mean modulus <1 for z≠0. At small s this is 1−(βs)² Var(X²)+O((βs)⁴). Purity refers to this deliberate loss of the scalar-clock readout and not a fundamental breakdown of unitary evolution.

## Arbitrary superpositions and ancillary systems in the full crossover band

More generally take any input number-trace density on the two signs and all physical volumes n≤C T², with C fixed. There is a genuine uniform distinction between lost **incoming** phase information and preserved **output** sideband coherence. In the positive number norm the true clock-sampled map, scaled by aT/(1−R⁻¹) in original scalar units, is within O_{C,R}(1/T) in trace-class channel norm of the following measure-and-prepare map:

1. Resolve the incident **sign and volume** in the trace data, keeping its conditional ancillary state if present.
2. For each resulting n and clock τ=Tu distributed with du/[u²(1−R⁻¹)], prepare the normalized physical volume vector with sine representative proportional to sin[n(b+βτ⁻² sin b)]/√n.

For the full actual constraint this statement applies to its right solutions; for positive-band Hilbert packets it applies on the compatible matched trace subspace, e.g. diagonal U or a preparation for which both signs have the stated band bound. It does not claim arbitrary incompatible traces are physical for a fixed U.

Here are the uniformity details. Exact first-order chiral composition is bounded on periodic H^{1/2} by the diffeomorphism bounds, even with an auxiliary Hilbert-space factor, so its scalar residual controlled in H^{−1/2} yields the previous O(1/T) in operator norm on the trace amplitudes. On the input n≤C T², replacing the characteristic phases by their expansion likewise costs O(1/T) in operator norm: interpolate the time-dependent argument diffeomorphisms along a straight homotopy and apply the chain rule to f' multiplied by their O_C¹(T⁻³) difference; the input band's H^{1/2} norm of f' is ≤CT²∥f∥_{H^{1/2}}. This argument avoids summing a one-volume error over an increasing number of occupied volumes.

The approximate clock map is C_τ M exp(iΛ l_τ) where C_τ is sine pullback under b↦b+βτ⁻² sin b, Λ=diag(dN,−dN), M(h₊,h₋)=h₊+h₋, and l_τ=τ−β/τ. On this input band, ∥C_τ∥≤C and ∥(∂_τ C_τ)P_band∥≤C/T. The conjugation by exp(iΛl) of a trace-class input is periodic with period 2π/d, and its mean is the complete sign-volume diagonal (all ±dn are distinct). Its mean-zero part has a trace-class primitive of norm at most 2(2π/d)∥input∥₁, dimension independently. Integrating by parts in l_τ with weight Tτ⁻²/(1−R⁻¹) and the two differentiable outer maps discards this part at O(1/T), not an entrywise bound that could grow with the number of channels. Normalizing the prepared columns does not change the answer at this precision: the sine pullback is 1+O(T⁻²) bi-Lipschitz with the same chordal distortion on the circle, hence its homogeneous H^{1/2} norm distorts by 1+O(T⁻²) by the double-integral norm. All estimates use operator norms, trace norms and periodic primitives unchanged on tensoring a spectator identity. Thus the approximation also holds with arbitrary entangled ancillary test systems (the linear clock map is only approximately trace preserving; conditioning on its actual trace gives the same asymptotic result on normalized inputs).

In particular unresolved scalar time erases coherence between independently incident carrier frequencies to this accuracy, but it does not turn the output into a classical diagonal volume distribution. The generated sidebands of one carrier oscillate at its same temporal frequency and retain their relative parity-locked amplitudes. Resolving the scalar-clock tags differently, as in [phase tomography](lqc-true-volume-clock-reflection-tomography.md), is a different measurement.

Lean 4.37.1 `LQCExponentialClockSidebandCoherence.lean` verifies the rank-one twin block, dark/bright amplitudes, phase-overlap numerator and purity curvature arithmetic. The uniform channel estimate, trace-norm convergence, rank identification and conditional physical interpretation are analytic.
