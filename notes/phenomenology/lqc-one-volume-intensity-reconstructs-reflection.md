[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# One minimum-volume detector locates the whole physical reflection using only clock intensities

A [previous true-lattice reconstruction](lqc-original-smallest-volume-tomography.md) required the **complex** waveform at the first volume to determine a wholly unknown state. With *controlled incident flux*, an independent outgoing phase reference is not necessary. Fix any bounded nonempty scalar interval J, and any unknown compatible regular original endpoint reflection U. For a known nonzero incident flux x let Ψ_U(·;x) be its actual matched zero wave, outgoing flux Ux. Record just the normalized original scalar-time distribution **conditional on n=1 and t∈J**:

    p_{U,x}(t)=|Ψ_{U,1}(t;x)|² / ∫_J |Ψ_{U,1}(s;x)|² ds,    t∈J.

The denominator is strictly positive by the original nearest-neighbor uniqueness. These phase-insensitive statistics on the *same single site and same gate*, for coherently chosen known inputs, identify the entire U. Absolute source normalizations need not be compared even between two different inputs; no volume >1 is directly observed. This is exact, noiseless identifiability, not robust finite-precision tomography or a way of reading an arbitrary unknown input from its intensity. The [true signed spectral packets](lqc-physical-wave-from-true-signed-spectrum.md) approximate each fixed-window probability in total variation before taking any inverse limit.

## Why deeper reflected channels do not hide under the low-volume signal

The actual single-volume complex position is real analytic in finite scalar time even for arbitrary weak flux inputs, by the finite-row time-ordered argument in the previous note. Its intensity is therefore real analytic too. Equality (or positive proportionality) of two intensity densities a.e. on J continues to all finite scalar times. This step is an exact uniqueness principle, not stable extrapolation. Set τ=e^{at}, y=Ux, and absorb the known scalar normalization by writing f(τ)=√(dτ) Ψ_{U,1}(log(τ)/a;x). The order-zero carrier is

    f(τ)=x₁ exp(idτ)+y₁ exp(−idτ)+O_x(τ⁻¹).

The reflected j-th flux first enters this same site at order p=2(j−1), with parent frequency −dj and a **known nonzero real** coefficient a_j/√j. Here a₁=1 and a_j is the signed downward link product from j to 1, obtained exactly as in the [all-order physical hopping cone](lqc-formal-all-order-volume-cone.md). The 1/√j factor is from flux to physical number amplitude. The incident j-th coefficient and all lower-slot corrections are also fixed by the known original gravitational rows. No unknown original high-volume tail can contaminate this order:

* If a pair of input traces has no volume ≤M, its position coefficients at all k≤M have zero free tail. Test the exact scalar oscillator at site k with its bounded sine Green kernel. Its forcing is τ⁻² times the three true adjacent rows of the weak solution. The full K norm is uniformly bounded by the trace norm; thus these finitely many positions are O_M(τ⁻¹) uniformly over the genuine unknown tail.
* Repeating the backward forced identity on k≤M−1 gains a second power, then on k≤M−2 a third, and so on. Specifically after h steps one has O_M(τ^{-h}) for k≤M−h+1, including the neutral diagonal forcing and the true lower ghost. At k=1 the result is O_M(τ^{-M}). For any required fixed p take M>p and expand only the remaining finitely many inputs with the controlled full propagator. This proves the requisite pointwise asymptotic order of the **untruncated wave**, not an assumption that high reflected channels are absent.

Consequently, suppose two reflecting laws have the same known input x with x₁≠0 and equal **absolute** intensities. Extract coefficients of bounded periodic leading terms by Cesàro integration over arbitrarily late τ; an o(1) remainder contributes nothing. At first order the frequency −2d immediately gives conjugate(x₁)y₁. Inductively assume the reflected rows through j−1 agree. The difference of the two true first-site fields now starts at order τ^{-2(j−1)} with coefficient a_j (y_j−y'_j) exp(−idjτ)/√j; the known incident parts exactly cancel. Multiplying the intensity difference by τ^{2(j−1)} leaves its interference with the order-zero carrier. At frequency −d(j+1), for j≥2, the coefficient is just a_j conjugate(x₁)(y_j−y'_j)/√j. The other beat j−1, its conjugate, and the self-square cannot contribute there. Thus every reflected coordinate agrees. Equivalently one can recursively subtract previously computed outgoing contributions and the known incident wave to recover each coordinate. An arbitrary j costs order τ^{−2(j−1)} in this measurement: identifiability is not a practical uniform signal-to-noise bound.

## Removing the unknown gain of this *conditional* detector

A normalized observed density fixes the entire late intensity only up to a positive constant. If fields from U,V for one known x give the same conditional data, put observed absolute intensities in the order |f_V|²=c |f_U|². The negative twice-carrier and DC terms give

    (Vx)₁=c (Ux)₁,
    (c−1)(c |(Ux)₁|²−|x₁|²)=0.

If the gain differs from one, the proposed alternative first-slot magnitudes obey |(Vx)₁| |(Ux)₁|=|x₁|². For the unit incident e₁ this is impossible unless both have modulus one, in which case both roots coincide. A zero outgoing first component likewise fixes c=1. Thus the first **unscaled** e₁ experiment already identifies every component of U e₁, including its relative phase versus the controlled incident e₁.

If |(Ue₁)₁|=1, unitarity implies the first output row is its phase times the first input component for every input. Hence |(Ux)₁|=|x₁|, the two possible gains coincide, and every controlled x with x₁≠0 gives its full Ux by the preceding induction. If |(Ue₁)₁|<1, there is instead a whole neighborhood of e₁ in which |(Ux)₁| < |x₁|²/||x||. For these inputs the alternative candidate would have |(Vx)₁|>||x||, violating unitarity. The gain is again uniquely fixed there. Equality of two bounded linear laws on this open set implies equality everywhere. Operationally one may add arbitrarily small known coherent probe directions to e₁; it is not necessary to accept a phase convention for the outgoing detector. The result uses actual unitarity in the conserved **flux** coordinates, not a fictitious equality of incoming and outgoing number norms.

Only counting *when* the smallest geometric volume occurs was used, for known preparations. Without those controlled incoming amplitudes, or with only a single integrated scalar count and no clock record, the result does not hold by this argument. Finite-noise analytic continuation and successive high-order subtraction are extremely ill-conditioned, especially for large j. The conclusion concerns the regular physical reflection U, not possible additional self-adjoint domain information outside its matched trace sector.

Lean 4.37.1 LQCExponentialIntensityOnlyExtensionTomography.lean checks the two positive-gain alternatives, removal of the ambiguity by the unit incident flux or equal moduli, all-j nonaliasing and the genuine two-quadrature reference inversion. The full time analyticity, true lattice tail estimates and exact infinite-channel identifiability are analytic.
