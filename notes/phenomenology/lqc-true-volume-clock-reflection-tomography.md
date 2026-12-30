[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Reconstructing the physical volume reflection using only scalar-clock–tagged volume counts

Work with the actual global positive-band packets [constructed for A_U](lqc-actual-on-shell-clock-packet-synthesis.md), all volume channels retained. The incoming flux is x=D^{1/2}g₊ and outgoing flux y=D^{1/2}g₋=Ux, both in Dom D^{1/2}. The scalar clock and the parameter d=√q/a are fixed to the original convention. The important distinction is that the volume PVM applied to clock-time counts measures the **number norm**, not the flux norm; ignoring this difference gives even a wrong mean volume when one mode is converted into another.

## Finite scalar window and stable high-volume weighting

For 0<ε<ρ take the actual positive spectral packet X_ε with fixed traces g and use a late interval τ∈[T,RT], fixed R>1. The physical scalar duration is (log R)/a, not infinite. Write P_T(n) for the probability of true volume n conditional on a click in this interval. Also record H_T(n), the same normalized time-volume count multiplied by exp(−2idnτ) before averaging. Its real and imaginary parts are obtained from the recorded clock readings with two bounded real weights; H_T is a statistic, not a complex-valued probability effect. No scalar momentum, derivative of the wavefunction or measurement of a quantum-state complex amplitude is required.

The estimates are uniform in positive-band resolution ε on a fixed bounded small band. At τ≥T₀, the fixed-trace Volterra equation gives ∥Y_E^g−Y₀^g∥_{X₁}≤C E ∥g∥_{Z₀}/τ. By the exact synthesis the same bound with E≤ε controls the packet. At E=0 the true propagation differs from exp(±iDτ)g_± by O(τ⁻¹∥g∥_{Z₁}) in X₀, and by O(∥g∥_{Z₁}) in X₁; weighted interpolation gives O(τ⁻¹ᐟ²∥g∥_{Z₁}) in X_{1/2}. In the integrated rank-one density conjugated by N^{1/2} the resulting trace-norm error is O_{g,R}(T⁻¹ᐟ²), by the rank-one difference bound and uniform half-energy norm. For the free traces, the nonzero harmonics have frequencies which are integer multiples of d. Integration by parts against T/(1−1/R) times τ⁻² gives O_R(1/(dT)) for each such term; for the diagonal statistics the sum is bounded by the (finite) flux norm. The same bounds hold for the measured diagonal crossed harmonic after multiplying each channel by its own unit-modulus factor. The overall auxiliary normalization is irrelevant because every displayed readout is conditional on the identical clock window. Thus the limits below commute with ε↓0; the packets already have them at any fixed sufficiently narrow positive band.

Let P(n), H(n), and M=Σ nP(n) denote the limits. Normalizing x to unit norm, with p_in(n)=|x_n|², p_out(n)=|y_n|², the ordinary volume counts give

    P(n)=[(p_in(n)+p_out(n))/n]/Σ_j[(p_in(j)+p_out(j))/j],
    p_out(n) = 2nP(n)/M − p_in(n).                               (1)

Indeed the unmodulated mean of |u_n|² is |g₊,n|²+|g₋,n|². Each conversion to flux costs dn, while both total fluxes are one. Equation (1) reconstructs the **whole outgoing probability law**, using only the unmodulated volume counts and the known incident probabilities. It does not reconstruct output phases. For exact transfer j→k, with j≠k, ordinary late-clock counts have P(j)=k/(j+k), P(k)=j/(j+k), mean 2jk/(j+k). They are not 50/50 simply because the incident and reflected flux each have unit magnitude. Multiply the dimensionless labels by 4λ if reporting the geometric |ν| of the original sector.

The first moment in (1) is a genuine unbounded readout, not automatically continuous under unweighted convergence. The preceding N^{1/2}-weighted bound resolves this: the normalized size-biased distributions nP_T(n)/Σ_j jP_T(j) converge in ℓ¹ at O_{g,R}(T⁻¹ᐟ²). If the detector only records n≤M_cut, its omitted size-biased probability is O_g(M_cut⁻¹): strict finite energy gives a uniform bound on the unnormalized second number moment and the measured first moment stays bounded below for nonzero g. Consequently the finite-range reconstruction of p_out costs O_{g,R}(T⁻¹ᐟ²+M_cut⁻¹) in total absolute error. The formal finite-T inversion may have small negative components; the estimate describes that error as well. An unbounded first moment is not asserted accessible with a fixed finite detector.

## Recovering reflection phases without measuring a complex wave amplitude

The demodulated statistic instead has surviving numerator g₊,n conj(g₋,n). Since w_n=dn, the normalization-free result is

    C_n(x):=2 n H(n)/M = x_n conj((Ux)_n)      (∥x∥=1).          (2)

All nonconstant frequencies 2dn and 4dn in that same channel wash out with the same weighted estimate. If the unmodulated window is used alone the data are insensitive to a scalar phase on an output row. Clock-tagged beat data retain this phase. For n≠j use only the known incident preparations x=e_n and x=(e_n+e_j)/√2. Then

    conj(U_nn)=C_n(e_n),
    conj(U_nj)=2 C_n((e_n+e_j)/√2)−C_n(e_n).

This identifies every requested finite matrix entry, including any diagonal reflection phase, from ordinary jointly sampled scalar clock and original discrete geometric volume. Projection errors are not amplified by a vanishing incident amplitude for these specified preparations. The closed extension as an abstract operator beyond its strict reflection sector is not inferred. The scalar origin and d entering the demodulation must be calibrated; a changed phase convention is not new physics.

This is identifiability **given known incident flux preparations**. The positive-band packet construction proves their normalizable realization for each admissible U. The mathematical calibration used to synthesize a packet can itself depend on U or measured spectral data; the result is not an unsupported blind preparation protocol. For distinct U tested with an identical unmodified auxiliary source, see the separate [symmetric threshold contrast](lqc-two-sided-threshold-and-fractional-rigging.md). Finally, normalization does not hide the cost of postselection: for this constructed family at fixed g the late interval has global probability of order 1/(T∥X_ε∥²), between constants times ε^{3/2}/T and ε^{1/2}/T. Only the conditional statistics above are order one.

Targeted Lean 4.37.1 `LQCExponentialVolumeClockTomography.lean` checks the exact squared true-channel beat including both quadrature signs, flux-weighted count and harmonic inversion with unknown common normalization, diagonal/off-diagonal phase reconstruction, and the two-volume mean. Strong packet synthesis, Hilbert-scale interpolation and convergence of the weighted clock measurements are analytic.
