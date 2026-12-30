[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A measurable harmonic formula for reading actual reflection amplitudes without analytic continuation

The [one-site uniqueness theorem](lqc-one-volume-intensity-reconstructs-reflection.md) need not rely on continuing data outside the observed times if the clock gate may be placed late. For a known incident flux x, y=Ux, the **whole leading coefficient** of every sum-frequency harmonic in the intensity of the minimum volume is a simple convolution, with a quantitative finite-window error. The original full coupled three-term recurrence is essential to its coefficients.

## The exact inward coefficient is j(−β/4)^{j−1}

Keep f(τ)=√(dτ) Ψ_{U,1}(log(τ)/a;x), so its leading carriers are x₁ e^{idτ}+y₁e^{−idτ}. Both signs of a parent j first arrive at the minimum volume with the same real coefficient b_j τ^{−2(j−1)}. In the original raw 1/n-weighted volume coordinates, flux normalization converts e_j D^{-1/2} to the same raw initial component 1/√d for every j. The inward link from k+1 to k at order two has numerator κ k(k+½), whereas the squared frequency detuning has magnitude d²(j−k)(j+k) and negative sign. Hence

    b_j = (−β/2)^{j−1} ∏_{k=1}^{j−1} k(2k+1)/[(j−k)(j+k)]
        = j (−β/4)^{j−1},             β=c²/q.

The k/(j−k) product is one. The remaining product of odd integers divided by (j+1)⋯(2j−1) is j/2^{j−1} by (2j−1)!=(2j−1)!! 2^{j−1}(j−1)!. This is the physical flux-to-first-site coefficient, not the unit-number-to-unit-number coefficient (the latter contains an extra √j).

For any fixed m≥2 choose R>1 and any nonzero nonnegative smooth window w compactly supported in (1,R). Normalize against its indicated weighted integral and demodulate at the actual integer frequency md:

    H_m(T)= T^{2(m−2)} ∫₁ᴿ w(u) e^{imdT u}|f(Tu)|² du
                          / ∫₁ᴿ w(u)u^{−2(m−2)}du.

Then uniformly in all unitary reflecting laws and unit incident x,

    H_m(T) = (−β/4)^{m−2} Σ_{k=1}^{m−1} k(m−k) conjugate(x_k)y_{m−k}
                 + O_{m,R,w}(T⁻¹).

Indeed a pair of opposite temporal signs beating at −md must have k+l=m. Its first possible order is 2(k−1)+2(l−1)=2(m−2), common to every contributing pair. Same-sign differences |k−l|=m first occur at least four powers later. Known higher-order physical row corrections cannot appear at this first order. All lower orders at other frequencies are suppressed to any prescribed power by repeated integration by parts in u against the smooth interior window (a rectangular window would *not* work here). The [uniform whole-tail induction](lqc-one-volume-intensity-reconstructs-reflection.md) permits truncation of the detailed expansion at arbitrarily high order **with a uniform bound on the error from all remaining actual volume inputs**. The finitely many low exact modes have a controlled expansion and residual. Thus the stated O(T⁻¹) is uniform for fixed m, not a resolution-independent all-m bound.

Equivalently the demodulated data, after stripping the known powers (−β/4)^{m−2}, are the coefficients of X'(z) Y'(z), with X(z)=Σ conjugate(x_k)z^k and Y(z)=Σ y_k z^k. Since x₁≠0 makes X'(0) nonzero, any finite list of reflected coordinates follows by triangular division. For incident x=e₁ in particular, the m=j+1 signal is simply j(−β/4)^{j−1} y_j+O(T⁻¹) after the prescribed rescaling; no large lower-frequency model signal has to be subtracted before demodulating.

## Only normalized counts, finite errors and the price of higher channels

The actual detector conditioned on n=1 and τ∈[T,RT] samples u=τ/T with density proportional to u⁻² |f(Tu)|², not an unweighted density. Its measured bounded harmonic is thus the empirical expectation of u² w(u)exp(imdTu). Multiplying by the stated power of T and divider gives H_m(T)/D_T, where

    D_T = ∫₁ᴿ u⁻²|f(Tu)|² du
        =(1−R⁻¹)(|x₁|²+|y₁|²)+O_R(T⁻¹).

For x=e₁ this denominator is bounded away from zero uniformly. The m=2 harmonic therefore gives z=y₁/(1+|y₁|²) with O(T⁻¹) error after the known clock factor. Unitarity selects |y₁|≤1, so invert using y₁=2z/[1+√(1−4|z|²)] on the disk |z|≤1/2. With noise, first project the estimated z to that disk. This gain inversion is uniformly Hölder-1/2; it is Lipschitz if |y₁|≤1−δ with fixed δ>0. These rules do not require an absolute rate or an output phase reference.

For fixed first j≥2 and e₁ input, suppose the bounded, *unrescaled* measured harmonics have absolute errors ≤ε. Using the calibrated gain in the j+1 formula gives a reflected-amplitude error bounded by

    C_j [ T⁻¹ᐟ² + ε¹ᐟ² + T^{2(j−1)} ε ].

If the absolute gain is independently known, or |y₁|≤1−δ and the normalization is recovered from the same clock, the bound becomes C_{j,δ}[T⁻¹+T^{2(j−1)} ε]. For fixed j the latter optimizes at T of order ε^{-1/(2j−1)}. Repeating with small coherent perturbations of e₁ reconstructs other columns as in the uniqueness theorem, subject to their separate gain and conditioning factors. With independent conditional detections the empirical mean of each bounded complex harmonic has root-mean-square noise O(N_det^{-1/2}); seeing a fixed order-one reflected j-slot above this sampling noise at large T requires parametrically more than T^{4(j−1)} conditioned events for vanishing error in that slot. This count does not include failures of the clock/volume postselection. Nothing claims uniform recovery of infinitely many channels at finite precision.

These are original conditional volume/clock counts in the specified model; the true signed-constraint packets realize the zero-wave distributions at each fixed gate before taking its late limit. The finite-order rate above describes the zero-wave observation error. Applying it to nonzero-width auxiliary packets also requires their local approximation error to fit within the specified ε; no universal exchange of the packet-width and high-harmonic limits is assumed.

Lean 4.37.1 LQCExponentialLowestVolumeHarmonicSignal.lean formally checks the all-j odd/even factorial cancellations in the physical raw path coefficient, its cleared normalized amplitude, and the relative order of competing clock frequencies. Uniform Fourier filtering, unknown-tail estimates and measurement error bounds are analytic.
