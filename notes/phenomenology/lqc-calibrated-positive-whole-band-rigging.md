[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Ordinary positive rigging on a dense calibrated test space for the full positive band

**Result.** For every regular reality-compatible A_U and every positive slope of the original negative-exponential LQC potential, the ordinary, unrescaled symmetric sharp/Gaussian/Abel average at constraint energy zero has an explicit nontrivial positive form on a dense invariant test domain. Its physical completion is the whole K=ℓ²(n⁻¹), via the *entire actual positive constraint-energy channel*. This is neither a choice of positive-frequency scalar-time Hamiltonian nor a claim that bare finite-clock sources all have ordinary limits. The choice of one-sided calibrated preparations is part of the statement.

## Anchor preparation rather than an abstract assignment of spectrum

Near the physical value the [actual full-line positive-band transform](lqc-actual-positive-band-density-and-threshold.md) takes A to multiplication by E on L²((0,r);K,dE); for an anchor input Lξ it is S(E)^{1/2}ξ. At positive E the density S(E) is injective; the estimate S(E)≥c√E T(E)*T(E), with T(E)=D⁻¹ᐟ²U*D⁻¹ᐟ² J(E), was established from the original two-sign currents. As in the [real clock-packet construction](lqc-actual-on-shell-clock-packet-synthesis.md),

    t∈K₁ ⇔ t=T(0)*v for some v∈K,
    ∥S(E)⁻¹ᐟ² J(E)*t∥ ≤ C E⁻¹ᐟ⁴∥v∥.

For smooth scalar χ compactly supported on the positive half-band together with its left endpoint, define an **actual** auxiliary state by applying energy-dependent anchor-channel coefficients χ(E) S(E)⁻¹ᐟ²J(E)*t to the anchor preparation on the band. Precisely, approximate the coefficients by simple functions, using disjoint genuine spectral projections on the anchor L; the norm of a simple preparation is computed by integrating its Gram against S(E)dE. The resulting original Hilbert-space vector has spectral transform

    f_{χ,t}(E)=χ(E) J(E)*t.

The potentially growing input coefficient has at worst E⁻¹ᐟ⁴ growth for each t∈K₁, and the resulting spectral waveform is bounded through zero. Approximating away from E=0 and then taking the lower cutoff down defines the same vector. No hypothetical S(0) is used in this calibration. In general it is not a source compact in scalar time. At threshold its channel amplitude is exactly χ(0)t since J(0)=I. Every finite volume-channel vector, and indeed all K₁, is available by this recipe. These are **calibrated source labels**; an actual measurement of the geometric volume on a finite scalar window uses the separate clock-wave construction, not merely the name of this basis.

## The dense domain and the actual ordinary group averages

Let D_off be the union of all bounded spectral ranges supported a positive distance away from zero, on both signs. D_off is dense in the full auxiliary Hilbert space because A has no zero atom; it is stable under A and its group. Add the finite sums of the preceding f_{χ,t}, or more generally the inverse transforms of K-valued continuous positive-energy packets supported in this small half-band with a finite norm-limit at 0+. One may use functions continuous near zero and square integrable away from it. This enlarged domain remains dense and is invariant under multiplication by E and exp(isE). The endpoint f(0+) is unambiguously defined: different decompositions differ only by terms vanishing near zero. The negative-energy content of tests in this domain is bounded away from zero. We have not arbitrarily declared the negative spectrum absent from the theory.

For f,g in this domain, in the usual symmetric convention,

    lim_{ε↓0} (2ε)⁻¹ <f,1_[−ε,ε](A)g>
               = (1/2)<f(0+),g(0+)>_K.

This follows by integrating continuous positive-side amplitudes on (0,ε). The normalized Abel kernel ε/[π(E²+ε²)] and normalized Gaussian exp[−(E/ε)²]/(√π ε) each have exactly half of their total mass on that side and give the same limit; integrals outside any fixed tiny neighborhood vanish by Cauchy–Schwarz and bounds on the kernels. The Gaussian/Abel kernels can equally be obtained by the corresponding regulated scalar integral of the **actual full constraint group**. No extra power of ε or logarithmic renormalization is put in the average. E times a test has zero endpoint, and exp(isE) leaves the endpoint unchanged; thus the form solves the diagnosed constraint and is group invariant. Its nullspace consists of zero-endpoint tests. The completion is K with half its usual inner product (equivalently the standard K after multiplication by 1/√2). Bounded operators in the genuine spectral representation with norm-continuous positive-energy limit and preserving the domain induce the limiting operator on this quotient and obey the adjoint condition. One can realize constant channel operators by this calibration; they need not equal bare geometric volume or scalar momentum.

This is a **full positive-channel** construction, not a proof that every potential choice of physically privileged test space gives K, or that the unprocessed compact-clock anchor density S(E) has a finite limit. The uncalibrated two-sided rigging question remains the genuine limit of the [operator-valued anchor measure](lqc-entire-band-one-clock-anchor.md). The actual localized-source discrimination and the real-geometric conditional wave packets are compatible with this explicit normalized sector; they address different preparations.

Lean 4.37.1 `LQCExponentialCalibratedWholeBandRigging.lean` checks endpoint normalization, preservation of the operator adjoint, density-factor cancellation and positive-window endpoint error. Whole-band completeness, spectral filtering, dense test choice and weak convergence are analytic.
