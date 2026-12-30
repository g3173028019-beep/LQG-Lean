[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A positive alternative: actual volume-smeared triads, the sharp-surface limit and the order of refinements

The negative result for a sharp sheet on the finite-time projective heat law does not rule out *all* continuous electric momenta. Here is one concrete SU(2) field-theoretic representation on the framed, marked three-torus. Its vacuum is a positive mixture over genuine smooth-enough background connections; **every smooth three-dimensional smearing** has a self-adjoint momentum. No sharp transverse surface can be represented regularly in that vacuum. Both the ultraviolet cost and the order of the two approximations can be calculated. We work in units absorbing the common 8πGγ convention. A deterministic su(2)-valued 1-form h smears the triad density by ∫ Eᵃᵢ hₐⁱ d³x.

## An actual integrated electric flow, not one generator per lattice edge

On an oriented arc with ordinary length transport B from the preceding heat-measure note, let B(t)=B(0,t) and solve the finite-variation ODE

    P'(t)=P(t) Ad_(B(t)) h_(e(t))(e'(t)),   P(0)=I,     B_h(t)=P(t)B(t).

h(t) is anti-Hermitian. Continuous B suffices; B need not be differentiable. For a finite smooth input this is exactly the variation-of-constants formula for replacing A by A+h. For the length-heat SU(2) Stratonovich transport driven by a common Lie-algebra Brownian increment, the finite-variation product rule gives the same shift with the *same* driver. The ODE itself requires no stochastic integral against B. Concatenation and orientation reversal follow by the ordered transport convention. Applying h then k gives h+k, even with noncommuting su(2) labels: (P_k(B_h)P_h(B))'=(P_k P_h) Ad_B(h+k). This is the translation group of the connection, not a pointwise commuting approximation of the color matrices.

At b>0 the real, measured subarc transport has independent virtual frames k_t of heat b. Insert smooth electric kicks exp[h(t_m) Δt_m] at true distinct interior midpoints of a partition of the physical arc, and multiply the actual subarc holonomies in order. Remove the outer virtual frames and the final B(t). The remaining product has factors

    B(t_m) k_(t_m)⁻¹ exp[h(t_m)Δt_m] k_(t_m) B(t_m)⁻¹,

in increasing order. This expression follows by actual cancellation of the intervening frames and transports. Conditional on B, the rotations are independent and have adjoint attenuation λ=exp(−2b). Write each kick quaternion as (c_m,s_m u_m); after the B rotation the mean factor is precisely (c_m,λ s_m Ad_B u_m). Consequently the **exact finite-mesh quaternion squared variance** about its conditional mean is

    1 − ∏_m [1−(1−λ²)sin²β_m] ≤ (1−λ²) Σ_m sin²β_m,

where β_m is the SU(2) eigenangle of the kick. This keeps all noncommuting ordered axes: independence multiplies quaternion means in that order; unit quaternions have norm 1 and the quaternion norm is multiplicative. For bounded h this tends to zero like the mesh. Each mean factor differs from exp[λ Ad_B h(t_m) Δt_m] by O(Δt_m²) in norm; the ordered telescope and ordinary Riemann convergence give the true ODE with drift λh. Dyadic refinements give almost sure noise convergence by the same variance bound; no jointly measurable continuum field of the independent k_t is postulated. Exterior frames and the final B are restored.

Thus the well-defined limit on any finite cylinder of the **unrenormalized** volume smeared electric action sends the latent connection label A to A+λh, while retaining the same length noise and virtual frames. For b=0 it is the undamped canonical volume-smearing action. For finite b>0 the finite renormalization h→h/λ realizes the full clean drift h if desired. This is an action on the represented measurable cylinder algebra/its von Neumann completion; a Riemann integral of infinitely many insertions need not define an element of the universal finite holonomy-flux polynomial algebra.

## The vacuum, implementability, and an exact flux cost

Take a centered Gaussian law ρ of periodic su(2)-valued 1-form coefficients in a fixed smooth color frame. One explicit choice has nine independent real components and per-real-Fourier-mode variance (1+|k|²)^(-6), in unit torus conventions. The expected H⁴ norm squared is finite since Σ_(k∈Z³)(1+|k|²)^(-2)<∞; almost every background is C² by Sobolev embedding. Define the real generalized-connection probability μ=∫ μ_(A,a,b) dρ(A), for fixed finite nonnegative a,b and fixed smooth q. The following arguments only require continuous sample A and enough shifts that the indicated holonomies make sense.

The background A is measurable from the **raw framed holonomy sample**. For each member of a countable family of marked short straight segments, read the matrices on mutually disjoint small translated copies converging to the segment. Conditional independence and bounded strong laws recover exp[−3(aℓ+2b)/4]Hol_A(e) from the mean. The positive known attenuation can be divided away. Short coordinate segments based at a dense set recover each Aᵢ there by differentiation and then everywhere by continuity. For a fixed manifold chart and a fixed segment, the translations avoid earlier copies by the elementary difference-set argument; all reconstructions are countable. Only the smooth background is claimed recovered this way, not the rough sample as a smooth connection.

This observable A(U) makes the equivalence criterion an iff: translating ρ yields the same change of density on the physical sample by composing its derivative with A(U). Conversely singular background laws give singular generalized-connection laws by that observable. For a smooth h the translated mixture is μ_(ρ+λh). If h has Fourier coefficients h_k (including the component indices), put

    ||h||_CM² = Σ_k (1+|k|²)^6 |h_k|².

The single real Gaussian mode's Hellinger affinity for displacement u is exp(−u²/(8 variance)). Multiplying these affinities gives equivalence under translation precisely when λh belongs to H⁶, otherwise singularity; equivalently this follows from the [Gaussian product criterion](https://doi.org/10.2307/1969123). Every smooth h belongs to H⁶. The same classification applies to lower-regularity continuous h for which the volume ODE construction is defined. One can use any nondegenerate trace-class background covariance of adequate spatial regularity in place of this example, with its corresponding Cameron–Martin norm.

For clarity about the measurable action, realize A, the ordinary length-noise drivers and virtual frames jointly. For each finite graph one chooses independent Lie-algebra Brownian increments on atomic edge interiors; reverse the oriented increment and the path ordering under reversal. The resulting transports satisfy exact common-refinement identities. Alternatively start with B at A=0, define B_A by the finite-variation ODE above, and add the germ factors afterwards. On this joint space translate the Gaussian label by λh, leaving the noise unchanged. The pullback of L²(μ) to the joint space is invariant: for every bounded continuous cylinder F, its translated value is the L² limit of functions of actual refined holonomies, as shown by the mesh variance estimate; the density derivative is a function of the recovered A(U). The inverse translation gives equality. This construction defines the action without assuming there is a single full-measure event on which uncountably many independently chosen path limits are simultaneous.

The usual square-root-density unitary restricts to L²(μ). For each h∈H⁶ it gives a strongly continuous one-parameter subgroup: the Riemann/ODE change in an arc endpoint is bounded by |t| times the integral of |h(e')|, and the square-root Gaussian translation is L²-continuous. Bounded continuous cylindrical tests are dense. The commuting translation group supplies self-adjoint Stone generators Π(h). Bounded smooth finite cylinders and the vacuum 1 are in the single-generator domain; differentiating the ODE gives the represented volume insertion, while differentiating the square-root density gives half the Gaussian score. In particular

    <1,U_t(h)1> = exp[−t² λ² ||h||_CM²/8],
    ||Π(h)1||²  = λ² ||h||_CM²/4.

No claim of invariance of the vacuum under these translations: its nonzero Gaussian electric fluctuations are precisely the cost of regularity. Fixed color frame, covariance and q are part of this particular state. These are not Gauss/Dirac observables or a construction of the full gravitational constraint dynamics.

## Approaching a sharp sheet physically changes the answer

Across x¹=0 in the flat torus take h_ε=ξ η_ε(x¹) dx¹ with fixed color generator ξ and smooth compactly supported real mollifier η_ε(x)=ε⁻¹η(x/ε), ∫η=1. Each h_ε is a true smooth 3D smearing. In the stated H⁶ covariance,

    ||h_ε||_CM² ∼ const · ε^(-13),      ||Π(h_ε)1|| ∼ const · ε^(-13/2);

the leading coefficient of the squared norm is the transverse area times |ξ|²∫|η^(6)|² in matching normalized coordinates. Thus for each fixed nonzero t the overlap of the shifted vacuum vanishes exponentially in ε^(-13). In fact U_t(h_ε)→0 **weakly**, not just in vacuum expectation: matrix elements of bounded multiplication-test vectors are bounded by their sup norms times the displayed affinity, and these vectors are dense. There is no unitary sharp-sheet limit. The single-arc singularity test in heat-measure-cannot-carry-surface-flux.md remains valid after the Gaussian mixture: its jump/no-jump limits did not depend on A.

There is also a physically visible order-of-limits effect at b>0. First resolving many smooth kicks *inside* the slab replaces h_ε by λh_ε. Shrinking the slab afterwards along one transverse analytic arc with one interior crossing gives in the clean B frame one deterministic impulse exp(λtξ), by continuity of B through the slab and its bounded integrated strength. In the original sharp-surface operation the same one crossing instead contributes k_p⁻¹ exp(tξ) k_p. On the nested-arc mean, their normalized half traces are respectively cos(λβ) and cosβ, with β the eigenangle of exp(tξ). They disagree in general although their small-field vector responses coincide to first order. Rescaling the slab strength by 1/λ matches conjugacy angle but leaves its clean color deterministic rather than the randomly rotated puncture color. At b=0 there is no such germ difference; vacuum sector orthogonality and the absence of a weak unitary sharp limit still hold for the chosen smooth Gaussian prior. This distinguishes a valid thick electric momentum from pretending to have restored the sharp AL surface algebra.

Native kernel LQG.Kinematics.ALVolumeSmearedTriadFlow, SHA 860629c35bff778364f3dd69ea9d14b7b74db6ebbc9047cec12e8d846eb4c6e0, checks the true SU(2) single-cell norm contraction, arbitrary-length ordered product norm and exact variance telescope, with the orientation-dependent vector discrepancy. The ODE, Brownian conditioning, Gaussian recovery and Hilbert/Stone conclusions are analytical arguments. Combine this with ALHeatSurfaceFluxObstruction for the distinct sharp-surface result.
