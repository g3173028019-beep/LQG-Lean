[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine initial Type D to Type I Weyl evolution in the selected scalar background

Consider exactly the original material solution and event of the preceding source-specific scalar-generated magnetic Weyl proof, not a new spacetime ansatz. The actual periodic scalar configuration φ0=ε(sin x+sin y), zero initial scalar momentum, flat homogeneous q=a0²δ, K=H0q, and true J=0 reference dust produces a nonzero magnetic Weyl derivative at x=π/2,y=0. At this same material worldline the true Lorentzian Weyl algebraic type changes immediately from D to I. This is a local consequence of the actual Einstein-scalar stress dynamics and the material physical curvature reconstruction.

Use a spatial orthonormal frame parallel along the genuine geodesic clock U from its common initial orientation. Set g_i=∇_{e_i} φ. With the Weyl convention of the directional optical theorem, spatial contraction of the Gauss equation and Riemann/Weyl decomposition gives
    E_ij = [ R^(3)_ij + (tr K) K_ij − K_i^m K_mj − R^(4)_ij/2 ]^TF.
Indeed the spatial contraction of Riemann is the first three terms in brackets. From Weyl tracefreeness the corresponding spatial Weyl contraction equals E, and the spatial contraction of the Riemann/Weyl Ricci correction has anisotropic part R^(4)_ij/2, with all remaining corrections proportional to the spatial metric. This proves the displayed identity with our positive initial K convention independently of any vacuum assumption.

Initially the first three terms are isotropic: R^(3)=0, K=H0I. The actual trace-reversed source gives R^(4)_ij=κ_E(g_i g_j+ρδ_ij/2), so
    E(t0) = −κ_E STF(g⊗g)/2 .
At the chosen event g=(0,ε/a0,0) and the previously proven B(t0)=0. Hence
    E(t0)=diag(λ,−2λ,λ),   λ=κ_E ε²/(6a0²)>0.
The usual self-dual Weyl map on complex bivectors is represented, up to a conventional common sign and choice of orientation conjugation, by Q=E+iB. Here Q is diagonalizable with one nonzero double eigenvalue and a distinct simple eigenvalue, i.e. Petrov Type D (not a Jordan-defective double eigenvalue Type II). This use of the complex representation is local algebraic classification, not the introduction of a new gravitational degree of freedom.

To determine the dynamics of that double eigenspace we must check the true electric time derivative, not merely infer a splitting from B' in isolation. Work in the chosen parallel physical frame, so derivatives contain the actual orthonormal-frame evolution automatically. The actual initial q_dot=2H0q is spatially homogeneous and K isotropic; hence (R^(3))'=0 on this slice. The spatial tracefree part of K' in the parallel frame is κ_E STF(g⊗g), from the exact synchronous spatial Einstein equation of the preceding proof. The coordinate to parallel-frame correction at t0 is proportional to K itself, so has zero tracefree part. Differentiating (tr K)K−K² at K=H0I yields tracefree H0(K')^TF, since the tr K' term is isotropic and the coefficients of K' are 3H0−2H0. The actual scalar momentum is zero initially everywhere, so in the same parallel frame
    g'_i= Hess φ(U,e_i)=e_i(Uφ)−(∇_{e_i}U)φ=−H0 g_i.
Thus the true spatial four-dimensional Ricci derivative has tracefree part −2H0κ_E STF(g⊗g), independent of the possibly varying isotropic reference density. The electric derivative is consequently
    E'(t0)=2H0κ_E STF(g⊗g)=−4H0 E(t0).
In particular the real electric derivative is still exactly isotropic on the degenerate (1,3) eigenspace, rather than supplying a possible complex off-diagonal cancellation.

The previous actual Codazzi and scalar stress result gave
    B'_13(t0)=B'_31(t0)=b=−κ_E ε²/(2a0³)≠0,
with all other entries at that event zero. The material proper-time Taylor data of the genuine complex matrix are therefore
    Q(t0+s)=Q0+s Q1+o(s),
    Q0=diag(λ,−2λ,λ),
    Q1 restricted to span(e1,e3) = −4H0λ I + i b [[0,1],[1,0]].
There is a distinct separated third eigenvalue −2λ. The characteristic equation of the scaled double cluster has roots μ=−4H0λ± i b. To make the small-time classification rigorous, order the physical frame as (1,3,2), and put the actual spectral variable z=λ+s μ. The 1×1 lower block of Q−zI tends to −3λ ≠0 uniformly on bounded complex μ. Taking its Schur complement eliminates that separated row and column. The double block divided by s converges uniformly on each bounded μ domain to (−4H0λ−μ)I+i b [[0,1],[1,0]], because all off-block entries are O(s) and the lower inverse is bounded. Its determinant converges uniformly to (μ+4H0λ)²+b². The two limiting roots are simple and distinct since b≠0. On disjoint sufficiently small circles around them this limiting polynomial has positive minimum modulus; by the holomorphic determinant comparison, for every sufficiently small positive s each circle contains one root of the scaled actual Schur determinant, counted with multiplicity. The third actual eigenvalue remains near −2λ by characteristic polynomial continuity, separated from both. Thus the actual three complex Weyl eigenvalues are distinct for every sufficiently small positive proper duration:
    λ+s(−4H0λ±ib)+o(s),   and −2λ+O(s).
The standard simple-eigenvalue condition of the self-dual Weyl operator is Petrov Type I. This argument only needs differentiable genuine material evolution, which the regular original background possesses. It does not turn a formal truncated characteristic polynomial into an exact finite-duration classification without the controlled small-time eigenvalue separation.

The resulting local Petrov transition of the same original background is operational in the previous resolved directional null optical dictionary, which recovers E and B from actual opposite-direction screen Jacobi curvature and the physical material metric. In particular the magnetic slope is measured by the real optical odd pair; electric derivative comes from the true original anisotropic stress and geometry. This is not a conjectured extra matter coupling, a new quantum gravity model, or a claim that this algebraic type transition is global wave emission. No classification is asserted beyond the short regular neighborhood or beyond the established original continuum principal/physical tangent geometry.

**Verification.** HanLiuActualScalarPetrovTransition.lean verifies initial electric eigenvalue coefficients, derivative coefficients for the isotropic extrinsic Gauss product and physical scalar redshift, complex block characteristic identity, and nonzero/distinct root identities. The actual ADM/Gauss time derivative and complex-matrix perturbative separation are analytic above.
