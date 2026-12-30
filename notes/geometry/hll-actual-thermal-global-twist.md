[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual global material twist distinguished by the full independent scalar thermal spectrum, and true restoring thermal geometry force

The earlier true nontrivial flat homogeneous torus geometry had a global horizontal material holonomy W at identical local curvature, volume and locally isometric positive-dust continuum trajectories. We now prove that the ORIGINAL independent real scalar itself distinguishes these actual global geometries by its full nonzero-mode thermal spectrum. The positive-temperature relative thermal free energy at fixed A,G is globally minimized by integer W (including zero), with genuinely positive Hessian at zero. Its derivative is exactly the thermal scalar stress force on the original canonical twist momentum, so a small flat global shear receives a true restoring material geometry response from a properly prepared thermal scalar population. No arbitrary vacuum subtraction, external extra dimension, or modified gravitational coefficient is used.

## 1. Actual scalar Hessian and all compact modes

Take the original actual regular homogeneous spatial metric
    q=A²dx²+G_AB(dy^A+W^A dx)(dy^B+W^B dx),
unit coordinate periods, A>0, G positive, W constant in space. Set true twist p=0 initially and mixed K=H I, H>0, independent scalar CENTER zero. These actual original homogeneous positive Gaussian-dust data have zero intrinsic curvature, same volume A√det G at fixed A,G, same local geometric energy and actual common pure-dust regular expansion for different W, as previously proven. W is actual global horizontal path displacement, not arbitrary scalar boundary twist. At fixed physical proper material slice the true independent scalar Hessian is (Π²/V+V q^{ij}ψ_iψ_j)/2 with V=A√det G. Each real periodic Fourier pair has true squared frequency
    λ_{n,m}(W)=(2π)²[(n−m·W)²/A² + mᵀG^-1m],
    n∈Z, m∈Z²,
excluding (n,m)=0 from oscillatory modes (the genuine separate homogeneous free scalar mode is kept the same). This follows directly from the original full inverse spatial metric q^xx=A^-2, q^xA=−W^A/A², q^AB=G^AB+W^AW^B/A². Counting one oscillator per nonzero ordered lattice vector means the real sine/cosine pair is counted once per member, consistent with the prior genuine scalar thermal spectrum. An integer change in W only reindexes n by integer m·W and leaves this unmarked scalar spectrum invariant; material labels themselves remain physical. For noninteger W there is a strict all-temperature distinction.

## 2. Genuine thermal partition inequality from the compact spectrum

Define the scalar heat sum Θ_W(s)=∑_{n,m} exp(−s λ_{n,m}(W)) for s>0 (including the common zero eigenvalue at this intermediate step). Fix m and write α=4π²s/A²>0. Exact one-dimensional Gaussian Poisson summation gives
    ∑_{n∈Z}e^{-α(n−m·W)²}
      =√(π/α) ∑_{r∈Z}e^{-π²r²/α} cos(2π r m·W).
All sums absolute at fixed s; the Gaussian Fourier transform gives this identity directly on the circle. Since cos≤1,
    Θ_0(s)−Θ_W(s)
      =√(π/α) ∑_{m,r} e^{-4π²s mᵀG^-1m}e^{-π²r²/α}
                       [1−cos(2π r m·W)] ≥0.
If W is noninteger, one component W_A∉Z; choose m=e_A and r=1. Its term is strictly positive, hence the difference is strictly positive for EVERY s>0. This is a strict spectral aggregate distinction of the original scalar modes on globally different real material geometries, despite identical local intrinsic curvature and volume. In particular W=(1/2,0) versus zero differs through all odd m_y shifted n; no identification of the two global geometries by a local coordinate change can identify their scalar periodic spectrum.

Pass to actual massless scalar oscillator frequencies ω=√λ with the elementary positive subordination kernel
    e^{-b√λ} = (b/(2√π)) ∫_0^∞ s^-3/2 e^{-b²/(4s)} e^{-sλ} ds
for b>0. This identity follows by Gaussian integration (and also holds at zero by direct substitution). Positive Tonelli and removal of the common zero mode give actual single-particle sums z_W(b)=∑_{(n,m)≠0}e^{-bω_{n,m}(W)}, with z_0(b)>z_W(b) for every b>0 and noninteger W. For fixed W the positive definite quadratic form bounds ω below by c_W |(n,m)|, proving finite thermal sums. The actual normalized nonzero-mode bosonic Gibbs comparison has
    log Z_W(β)=∑_{j≥1} z_W(jβ)/j,
    F_W(β)=−β^-1 log Z_W(β).
Every sum converges, by the positive mode gap and polynomial multiplicity estimate. This is the relative thermal partition with zero-point oscillator energy excluded, exactly the earlier true finite-energy thermal occupation construction, not absolute vacuum renormalization. Thus F_0(β)<F_W(β) for EVERY β>0 and noninteger W; equality holds for integer W by lattice reindex. This is a strict global minimum of actual relative free energy at zero modulo integer shear. It is not a statement that arbitrary quantum evolutions thermalize or that every observer assigns the same compact-cycle marking.

## 3. Strict actual stiffness and physical twist force

At W=0 the heat first derivative is zero. In any true material transverse direction u≠0, the exact second directional difference is
    ∂_u²(Θ_0−Θ_W)|_0
      =(2π)²√(π/α) ∑_{m,r} r²(m·u)²
                       e^{-4π²s mᵀG^-1m−π²r²/α} >0 .
Choose m one coordinate with m·u nonzero and r=1 for strictness. One can differentiate the subordination and thermal sums to transfer this stiffness: for W in a compact neighborhood of zero the true λ quadratic form is uniformly elliptic in the lattice labels, with ω first/second W derivatives O(|(n,m)|), nonzero mode gap fixed. Exponential thermal weights thus dominate the differentiated mode sums absolutely. Equivalently the differentiated Poisson heat expression is dominated in s near zero by Gaussian bounds times e^{-c/s} (r≠0), and at large s by e^{-c s} (m≠0) times a polynomial; the factors r²(m·u)² are harmless under these estimates. Therefore the second derivative of F at zero in every nonzero u is strictly positive and finite, with no ultraviolet vacuum term. When G=B²I the transverse square-lattice reflections and swap give its Hessian a positive scalar multiple of I. This is a genuine finite compact thermal contribution, sensitive to the actual global geometric modulus, not the local metric-only vacuum shear divergence previously distinguished.

Now choose the true scalar tangent thermal occupations n_β(ω)=(e^{βω}−1)^-1 on each such regular geometry at the prepared observation time. This is a positive finite-energy relative covariance state; the earlier actual thermal/covariance preparation and source derivative consistency supply its true physical state comparison. Differentiation of the genuine thermal free energy gives
    ∂_W F_W(β)=∑_{n,m≠0} n_β(ω) ∂_W ω.
This equals EXACTLY the expectation difference relative to its common zero-occupation reference of ∂_W H_S, because EACH actual oscillator H=Π²/(2V)+V ω²ψ²/2 has ∂_W H=V ω(∂_Wω)ψ² and relative variance n_β/(Vω); V independent of W. This is the same true scalar gradient stress variation of the original full inverse geometry as the previous twist coupling proof. The actual original gravitational twist momentum therefore has relative material-time force
    δp_A,t = −∂_{W^A} F_W(β)
at the prepared slice (pure homogeneous gravity H independent W). In small nonzero W this is a strict restoring force in the pairing W·δp_t<0 by the positive Hessian. For G=B²I and W=(ε,0), small ε>0, the actual second component force vanishes by reflection, first is strictly negative. With initial p=0 and actual same gravity state, W_1,t=κ A B^-4 γ^-1 p_1, so the resulting actual centered global geometry response starts moving opposite to the initial nonzero material shear at sufficiently short positive material time. This is a true source-level physical matter/geometry effect, not an independently imposed thermal potential. The exact Gibbs state is used at its specified initial physical slice; subsequent actual scalar evolution need not be Gibbs, hence no indefinite restoring dynamics or equilibration is asserted. The true relative initial reference density adjustment at fixed gravity is minus the actual finite thermal energy and is admissible with sufficiently small physical relative perturbation; actual homogeneous momentum is zero, with full signed-source Ward bookkeeping.

## 4. Original source transfer and scope

The earlier true finite graph scalar Hessian, uniform high-mode thermal occupation tail and actual homogeneous/regular relative stress proofs apply here to the genuine mixed positive metric (not a diagonal substitute), because its regular positive volume and complete gradient stencil have the same uniform ellipticity and smooth convergence. At each fixed W in the positive compact chart the actual spectral transfer and thermal relative covariance reproduce the full scalar sums after the ordered resolving comparison. Even if one only retains the finite-mode tail proof first, positive thermal occupation exponential suppression and uniform mode Weyl bounds allow the full trace limit. The force is a true smooth metric variation in the original regular full Gauss chart and hence is the actual relative geometry response as already established, with true fixed compact finite-time physics. The strict global spectrum/free energy theorem concerns the original continuum positive scalar Hessian and its actual compact homogeneous spatial geometry at a specified regular physical slice. It does not claim an exact arbitrary coarse-lattice spectral degeneracy, full interacting finite-Planck Gibbs equilibrium of gravity, absolute vacuum subtraction, or unscaled fixed-hbar continuum. It supplies a concrete physical matter probe and force for the actual nonlocal geometry on the original regular source.

**Verification:** HLLActualThermalGlobalTwist.lean checks exact integer reindex/half-shear frequency identities, positive Poisson term and strict Hessian sign, and original proper-time twist acceleration algebra. The all-mode Gaussian Poisson formula, subordination and genuine Gibbs scalar force and original relative source comparison are analytic proofs above.
