[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A different clock failure: true pressureless Brown dust with exactly constant rest energy at a curvature singularity

**Why distinguish this example from the positive-Gaussian cusp?** There the Gaussian |C| sign became nonsmooth at nonzero triad and without divergent incoming curvature. Here an ordinary positive-density Brown dust congruence with *zero momentum in its material frame* encounters a genuine geometric pancake: curvature diverges, the transverse area stays finite, the total slice volume stays finite and positive, and the Brown rest Hamiltonian per coordinate cell remains exactly constant. There is no clock-sign crossing. The geometric solution is a familiar plane-symmetric dust class, not a new cosmology. For a primary presentation of the flat-slice plane-symmetric subcase see [arXiv:1902.09064, Sec. 3.2](https://arxiv.org/abs/1902.09064). We use the contracting time orientation, not an expanding-to-contracting turnaround.

**Exact Einstein flow.** Compact x of period 2π and fixed y,z periods; zero cosmological constant, Einstein coupling κ>0. Let T=T0−τ be decreasing for future material proper time τ and choose any smooth periodic b(x) with T0>b_*=max b>0. Until T=b_* consider
     
    ds² = −dτ² + [(T−b(x))/T^{1/3}]² dx² + T^{4/3}(dy²+dz²),
    U=∂_τ,     κρ=4/[3T(T−b(x))].
    
This is not a test congruence in a fixed geometry. The supplied independent 4D Christoffel/Ricci replay checks G_{ττ}=κρ and every other component zero, allowing arbitrary b(x). The local volume D=T(T−b) while the x-normal orbit area is A_x=T^{4/3}. The common positive continuum clock densities are h_B=h_G=Dρ=4/(3κ), and all C_i vanish. The comoving dust coordinate time therefore has fixed nonzero positive energy independent of how close this collapse is. The true R_4=κρ and Ric_ab Ric^ab=(κρ)² both diverge at the first shell; it is not just a null parametrization with finite curvature. Intrinsic three-curvature is nevertheless zero on each regular slice (spatially reparametrize x), and the directional connections in the diagonal triad are bounded as T decreases to b_*>0 because both directional *length derivatives* are bounded. Divergence of the extrinsic endomorphism comes from division by the collapsing longitudinal length, not diverging raw holonomy angles.

For b=b0+d cos x, 0<d<b0, the total slice volume per transverse coordinate area is 2π T(T−b0), positive at T=b0+d. The volume-weighted quadratic Ricci reading is
     
    integral D Ric_ab Ric^ab dx = 32π/[9T sqrt((T−b0)²−d²)].
     
Thus a nondegenerate isolated first pancake has a square-root divergence in this spatial integral, despite exactly constant total rest energy. At any fixed nonsingular T the original Gaussian and Brown graph primitive densities on smooth true Gauss data converge to the displayed positive value. This statement is not a proof that a fixed finite quantum graph duplicates the whole collapse.

**Original cubic initial data, not an arbitrary density grid.** In a global diagonal gauge the spatial coframe is ℓ_x dx, ℓ_y dy, ℓ_z dz with ℓ_x=(T−b)/T^{1/3} and ℓ_y=ℓ_z=T^{2/3}. The torsion-free spatial connection vanishes in this gauge. Take the actual SU(2) link holonomy of A=βK along each axis (the x-axis integral is allowed); it rotates about the corresponding internal axis. Assign normalized face fluxes p_x=ℓ_yℓ_z e_x, p_y=ℓ_xℓ_z e_y, p_z=ℓ_xℓ_y e_z sampled on each x layer. An x-edge has constant own flux, and y,z edges stay in one layer; therefore outgoing minus transported incoming flux vanishes *exactly* at every site. This is a direct smooth sampling chosen in that chart and its gauge orbit, not a claim that arbitrary non-Abelian face transports give these same raw fluxes. The classical principal HLL vertex volume from centered edge pairs is, after the standard fixed overall volume normalization, exactly μ³D(x_l); the total volume quadrature for the cosine is exact on every n>1. The x-normal face area is independent of x. At a fixed T>b_* this defines genuine regular starting data for both true graph clocks. On a diagonal of T values approaching b_* one can take the grid and subsequently the semiclassical parameter sufficiently fine per nonsingular slice. That is a sequence of Cauchy data, not physical propagation through the degeneracy on one grid.

**Sharp sampling requirement for the inverse-volume readout.** Since the material rest mass is fixed, the continuum volume-weighted Ricci-squared is proportional to the reciprocal of the normalized vertex volume at the starting slice. Consider that calibrated geometric reciprocal on the *actual* above flux labellings; it does not postulate a particular inverse-volume operator at the singular node and does not replace the full discrete Hamiltonian by its continuum value in a boundary layer. Up to the common factor 16/(9T), the normalized n-layer sum at offset α is
     
    Q_n = (1/n) sum_l 1/[T−b0−d cos(2π(l+α)/n)] .
     
Put cosh η=(T−b0)/d, so its continuum mean is Q=1/(d sinh η). The Poisson-kernel Fourier series is absolutely convergent at every T>b_*. Only multiples of n survive uniform sampling. Summing those modes gives the exact all-mesh formula
     
    Q_n/Q = sinh(nη)/(cosh(nη)−cos(2πα)).
     
Uniform relative recovery over translations occurs if and only if nη tends to infinity, equivalently n sqrt((T−b_*)/d) tends to infinity as the first pancake is approached. In the critical layer nη→λ>0, a shell aligned with a node gives coth(λ/2), a half-cell translation gives tanh(λ/2); their product is one yet neither is the continuum result. In the unresolved regime nη→0 these two contrast factors respectively diverge and vanish. This is a real phase sensitivity of normalized graph geometry tending to a point with zero volume. It is not a proof that the HLL volume regularization resolves or fails to resolve a particular physical singularity; such a statement would require the true time-dependent quantum state and its operator domains.

**Verification.** The exact 4D stress check is independent of the Lean leaf, which verifies the rest-mass factor and centered/half-shift kernel algebra. The continuum solution, Fourier identity and graph Gauss/volume derivation are analytical.
