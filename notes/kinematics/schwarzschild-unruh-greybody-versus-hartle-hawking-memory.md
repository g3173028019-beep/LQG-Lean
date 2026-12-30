[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Graviton memory is representation-dependent: Hartle–Hawking thermal versus greybody-filtered Unruh radiation channels

A nonzero soft displacement is disjoint from ordinary graviton vacuum Fock space, but that statement cannot simply be carried over to every black-hole state. On the actual exterior Regge–Wheeler/Zerilli radiative algebra, at a fixed physical ℓ≥2 in either parity:

* In the equilibrium prescription with both asymptotic channels thermal at inverse Killing temperature β, **every finite-radiated-energy classical displacement is normal in the thermal representation**, including a smooth nonzero memory. No sequence of finite-aperture quantum measurements on a single preparation distinguishes it perfectly from the thermal reference.
* In the Unruh exterior prescription, past infinity is vacuum and the past-horizon channel is thermal. The actual graviton greybody factor extinguishes low-frequency Hawking occupation at **future null infinity**, so a smooth nonzero infinity-channel memory is still disjoint there and is detectable by the previous logarithmic optical windows. Future-horizon marginal soft displacements, by contrast, are norm-implementable in their thermal infrared sector.
* In the *joint* Unruh radiation algebra the two output channels are correlated, not independent baths. For smooth finite-energy news with definite zero-frequency limits and a positive-power modulus of continuity at zero, the joint displaced representation is normal relative to Unruh precisely when its future-infinity memory vanishes; the finite smooth future-horizon memory alone labels no disjoint sector in this class.

These are statements about explicit free, exterior gauge-invariant positive-Killing-frequency radiative states. They do not construct a nonlinear spin-two Hartle–Hawking state across the bifurcate horizon, distinguish full God-given BMS vacua independent of representation, or model gravitational backreaction and evaporation.

## A transparent criterion for Weyl displacement in a thermal channel

Normalize one oscillator test as F(k), news displacement α(k)=Nhat(k)/sqrt(k) up to the shared gravitational constant, with energy proportional to ∫k|α(k)|²dk. For a stationary gauge-invariant Gaussian occupation n(k), the doubled Bose representation is

    π_n(W(F))=W_0(sqrt(1+n) F ⊕ sqrt(n) conjugate(F)).

The classical Weyl phase is 2 Im〈α,F〉. Its continuous implementer of minimal doubled-vector norm is

    g=(sqrt(1+n) α/(1+2n), −sqrt(n) conjugate(α)/(1+2n)),
    ||g||²=∫ |α(k)|²/(1+2n(k)) dk.

Indeed pairing the two components against the displayed test, with the imaginary sign reversed under conjugation, recovers exactly the required phase. The pointwise minimum is the ordinary sum-of-squares identity, not norm counting by analogy. Thus finiteness gives a Weyl unitary on the doubled space, normality and nonorthogonal representing vectors relative to the reference. Conversely, if the phase is not continuous for the one-particle test norm, a sequence of tests tending to zero with fixed separating phase gives strong limits I versus a different scalar and hence disjointness. For the smooth memory instances below such tests are the explicit calibrated retarded-time windows of the preceding notes. This is the [Araki–Woods free Bose representation](https://doi.org/10.1063/1.1704002) applied to the actual reduced graviton channels; it does not assert a thermal state is trace class or globally vacuum-Fock normal in continuous volume.

For n_β(k)=(exp(βk)−1)^−1, the reciprocal covariance is tanh(βk/2). Since tanh(βk/2)/k≤β/2, every finite-energy profile Nhat∈L²(dk) has finite norm in the above criterion. In particular perfect discrimination is impossible even if the full time axis is tested once: doubled-space vectors representing the two states have strictly positive overlap exp(−||g||²/2), and the usual global pure-vector lower bound bounds the error for every subalgebra measurement as well. This lower bound is enough; it need not be called the exact fidelity of an arbitrary type-III restriction.

The optical detector explains the difference operationally. A test of unit gain for arbitrary waves in [−T₀,T₀] uses f=1 there. The equilibrium variance is proportional to ∫₀^∞ k coth(βk/2)|fhat(k)|²dk ≥ (2/β)∫₀^∞ |fhat(k)|²dk. Parseval gives a strictly positive duration-independent floor. Unlike the vacuum case, lengthening the collection time cannot drive the unit-gain noise to zero. In both-channel equilibrium a unitary scattering matrix leaves the equal occupation n_β I invariant. Use β=8πM for the nonrotating Hawking temperature in the usual fixed geometric units; the representation comparison also holds at any β>0.

## Real Schwarzschild greybody versus an ideal thermal blackbody at infinity

Let Γ_ℓ(k)=|T_ℓ(k)|² be the actual transmission probability. The physical two-parity threshold from the preceding Schwarzschild soft-channel note is Γ_ℓ~c_ℓ k^(2ℓ+2) with c_ℓ>0. For the Unruh exterior incoming state, passive two-channel scattering therefore gives exact marginal occupations

    n_I⁺=Γ_ℓ n_β=O(k^(2ℓ+1)),       n_H⁺=(1−Γ_ℓ)n_β~1/(βk).

This is the same Hawking-plus-greybody mechanism as in [Page’s calculation for a nonrotating hole](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.13.198). It is incorrect to insert a naked Planckian distribution at future infinity for this question. The infinity covariance 1+2n_I is bounded above and below on all positive frequencies for fixed ℓ; the horizon reciprocal covariance divided by k is bounded both near zero and at infinity. Hence at infinity the normal-displacement criterion has the same infrared classification as vacuum Fock and the log-window vacuum noise bound only changes by a finite factor. The Weyls again have different strong scalar limits for different smooth infinity memories. At the horizon all finite-energy soft displacements are normal *relative to the horizon marginal*, not necessarily relative to a separate vacuum. This does not identify the entire infinity Unruh marginal with a globally Fock-normal thermal distribution; the result is specifically about displacement normality and the observables just tested.

For joint output one must retain the off-diagonal covariance. Its determinant in units of vacuum variance is (1+2Γ n)(1+2(1−Γ)n)−4Γ(1−Γ)n²=1+2n, not the product of the marginals. Rotate a proposed output displacement back by the true unitary scattering matrix S(k). The exact norm criterion is

    ∫ [|(S*α)_I⁻|² + |(S*α)_H⁻|²/(1+2 n_β)] dk.

The second term is finite for any finite radiated energy. The cold input news equals a unit-modulus-at-zero reflected multiple of the outgoing infinity news plus T*=O(k^(ℓ+1)) times the outgoing horizon news, with the positive-power threshold error from the actual Jost analysis. If the former has nonzero memory the cold integral diverges logarithmically; a finite limit of horizon news cannot cancel it. If the former vanishes at positive power, both terms are finite. This proves the stated joint criterion without discarding correlations. In particular the previous Schwarzschild incoming I⁻ memory pulse is still globally distinguishable on this background, despite Hawking radiation, whereas the same classical displacement in a bath *also* thermal at past infinity is normal.

**Verification.** ALSchwarzschildThermalMemory.lean checks the doubled-space minimal-norm identity and optimizer, determinant including the greybody correlations, equal-temperature invariance and the exact Bose inverse formula. Positive-frequency radiative dynamics, the Araki–Woods representation, and continuum infrared tests are analytical. No assertion is made for massive fields, arbitrary tensor harmonic sums without energy control, finite sampling of a nonlinear horizon memory charge, or a complete interacting QG Hilbert space.
