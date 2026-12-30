[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual scalar stress creates optical magnetic Weyl from the homogeneous initial geometry

The previous true original Han–Liu material causal response and null Weyl optical tomography applies to the genuinely nonzero smooth background family, with homogeneous spatial metric and extrinsic curvature on the initial slice, independent scalar center εχ, zero initial scalar canonical momentum, and J=0. Here the actual original spatial Einstein equation forces a magnetic Weyl component immediately after that initial slice for one explicit smooth scalar center. The original reference density absorbs the physical scalar and geometry normal energy residual; the full anisotropic scalar stress is retained. This provides a genuinely dynamical local curvature observable for the already established physical optical dictionary, rather than an arbitrary prescribed Weyl curvature.

Use periodic material coordinates x,y,z with initial q=a0² δ, a0>0, initial extrinsic curvature K_ij=H0 q_ij, and the convention K_ij=(1/2)∂t q_ij for the true material clock U. Choose the actual scalar initial field
    φ(t0,x,y,z)=ε(sin x+sin y),  ∂tφ(t0)=0
on the periodic torus. This analytic profile belongs to the original arbitrary smooth scalar-center family; choose nonzero ε sufficiently small so that the genuine initial material dust density is positive and its normal reference chart stays regular. The homogeneous gravity momentum constraint and zero initial scalar momentum make the actual Gaussian reference momentum J zero initially, and its exact transport preserves J=0 throughout the background. Here ρ is the true constraint residual, not an assumed homogeneous prescribed dust density.

At t0 the spatial metric is flat and K homogeneous, so the physical magnetic Weyl B=(1/2)ε_i{}^{kl} C_{kl j0} vanishes. With the signature and Riemann convention of the previous true optical tidal theorem, Codazzi reads R_{klj0}=D_k K_jl−D_l K_jk in the proper frame. The Riemann-to-Weyl trace correction to its ε contraction is antisymmetric in i,j (because the only surviving mixed Ricci term is a spatial epsilon contracted with Ric_{0m}). Since B itself is symmetric, its value is exactly
    B_ij= sym_ij [ε_i{}^{kl} D_k K_jl].
This identity needs no restriction on the later scalar momentum; the trace-term antisymmetry removes the true mixed Ricci contribution even when it is nonzero.

The actual spatial trace-reversed Einstein equation on this material solution is
    R^{(4)}_ij=κ_E(∂_iφ∂_jφ+ρ q_ij/2),
with the original independent scalar and material dust, κ_E=8πG. The true synchronous Gauss evolution identity with K=(1/2)q_dot is
    R^{(4)}_ij=R^{(3)}_ij+∂t K_ij+K K_ij−2 K_i{}^m K_mj.
Initially R^(3) vanishes and the remaining K contractions combine to H0² q_ij. Hence initially
    ∂t K_ij=κ_E ∂_iφ∂_jφ+(κ_Eρ/2−H0²)q_ij.
The second term may vary spatially because the actual material density varies, but its symmetric spatial curl vanishes:
    sym_ij [ε_i{}^{kl} q_jl ∂_k f]=0.
The time variation of the spatial derivative in the curl gives no initial correction: q_dot=2H0 q is spatially homogeneous on this initial slice, so the initial Christoffel time derivative vanishes in these coordinates, and D_k K_jl=0 initially. The time variation of the physical frame and epsilon likewise multiplies the initially zero derivative, hence vanishes in B_dot. We obtain directly from the true original evolving geometry
    ∂t B_ij(t0)=κ_E sym_ij [ε_i{}^{kl} (D_k D_j φ)(D_l φ)] at t0.
The derivative of the other scalar-gradient factor has symmetric k,l Hessian and cancels by ε. This is an actual anisotropic stress term; the reference dust has no spatial stress to cancel it.

Choose the event x=π/2, y=0 (arbitrary z). In the oriented initial physical orthonormal material frame, the actual derivative data are
    g=(0, ε/a0, 0),    Hess φ=diag(−ε/a0², 0, 0).
More generally for the selected separable scalar center, g_x=ε cos x/a0, g_y=ε cos y/a0, h_x=−ε sin x/a0², h_y=−ε sin y/a0². With ε_123=+1 the nonzero magnetic derivative entries are
    B_dot,13=κ_E h_x g_y/2,    B_dot,23=−κ_E h_y g_x/2.
Thus at the chosen event
    B_dot,13=−κ_E ε²/(2 a0³) ≠0,    B_dot,23=0.
Smoothness of the actual original background evolution on the established regular interval and B(t0)=0 give B_13(t0+s)=−s κ_E ε²/(2 a0³)+o(s) along that material worldline. In particular the exact real local magnetic Weyl is nonzero for all sufficiently small positive proper durations (at fixed nonzero ε), not just for a formal isolated matter gradient.

The true directional optical dictionary from the previous proof measures it. Choose propagation directions k_±=e0±e2 with cyclic screen (e3,e1). Their genuine leading geometric-optical Weyl diagonal difference is
    T_{−,33}−T_{+,33}=4 B_31.
At the chosen later event its leading slope at t0 is −2 κ_E ε²/a0³. Both directions have the same true material proper-time affine normalization and the same initial physical screen orientation. Their difference removes the electric diagonal part even when that part changes with the nonlinear actual backreaction. These true compactly localized optical ray-pencil measurements detect dynamically generated magnetic Weyl, while the original scalar field directly determines the source pattern. No artificial gravitational wave initial mode or alternate scalar coupling was inserted.

This is a local genuine background evolution consequence in the previously identified original continuum principal sector and its resolved tangent optical detector; it does not prove nonlinear gravitational-wave scattering from this data, nor full quantization of magnetic Weyl on the fixed graph. Magnetic Weyl is the local curvature component measured, without identifying it alone with a global radiation flux.

**Verification.** HanLiuActualScalarGeneratedMagneticWeyl.lean checks isotropic symmetric-curl cancellation, the selected scalar gradient/Hessian coefficient, strict nonzero slope, and optical opposite-direction magnetic extraction. The original exact ADM/Codazzi and smooth physical material evolution steps are analytic above.
