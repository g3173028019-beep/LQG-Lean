[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Absolute fixed-Planck area, macroscopic Wilson transport and volume/energy budgets

The previous [actual empty-star transition](hll-actual-empty-star-refinement-obstruction.md) computes a genuine nonzero full Lorentzian matrix element m₀. Here we strengthen the fixed-geometry refinement constraint by two independent actual physical measurements: a simple Wilson product along a fixed-size contour, and the exact positive volume created at a star. Neither result relies on independent microscopic states. The Wilson result is purely kinematical and uses **no** upper spin moments whatsoever; the energy/dynamics statement adds exactly the regularity requirement of the earlier commutator theorem.

## 1. Even macroscopic bare Wilson products must remain Haar on the sparse area ensemble

Fix original nonzero ℏ and β in the standard HLL graph, Gauss-invariant physical Hilbert space, with any additional scalar factor. On the N³ material torus let the actual area integrated over the N parallel sheets in each axis direction, divided by N, be Abar_N. Assume its expectation is bounded independently of N. The positive area gap a_* of the actual individual transverse Casimir implies
    Σ_e δ_e ≤ C N/a_*,   δ_e=Pr(j_e≠0).
There is no assumption on higher moments, purity, gauge intertwiner choice, geometric correlations, or entanglement with scalar degrees of freedom.

Consider a gauge-invariant bounded conjugacy-class function f of the actual ordered holonomy U_L around a material simple loop L (no repeated edge), with ||f||∞≤1; Wilson characters and near-identity spectral intervals are examples. For **any one** edge e of that loop, let P_e be its spin-zero projector, the rank-one projection onto the constant in the L²(SU₂) edge factor. On the full Hilbert, hence on its gauge invariant subspace,
    P_e f(U_L) P_e = m_f P_e,   m_f=∫_SU₂ f(U)dU.
The product may include h_e or h_e^-1; for either orientation one independent Haar integral gives the same result for every fixed choice of the other holonomies. This is an exact conditional integration with identity on all other edge and matter factors, not an independence assumption on the state. Gauss invariance does not alter it: P_e commutes with both endpoint actions and f is a conjugacy-class function.

For a normalized state Ψ, putting P=P_e gives
    |⟨f(U_L)⟩−m_f|
      ≤ |⟨(1−P)Ψ,f Ψ⟩|+|⟨PΨ,f(1−P)Ψ⟩|+|m_f| δ_e
      ≤2√δ_e+δ_e≤3√δ_e.
The identical result for mixed states follows by purification or convexity. In particular non-Haar contrast c>0 forces δ_e≥c²/9 on **every** traversed edge. A single long loop cannot get a genuinely non-Haar distribution by polarizing only one edge and leaving the others exactly Haar.

Choose any fixed material-size contractible rectangular contour in a coordinate box and its nearest lattice version L_N, or any family of simple loops with a distinguished first edge. Consider all its material translates v with v in a fixed nonempty open region, keeping the contour in a regular chart; choose distinct marked first edges for these translates. There are M_N=Θ(N³) such positions even for a contour of fixed positive material size (then its edge count is Θ(N)). Cauchy–Schwarz and the area bound now give
    (1/M_N)Σ_v |⟨f(U_{L_N+v})⟩−m_f|
       ≤3 sqrt((Σ_v δ_{e(v)})/M_N)=O(N^-1).
No factor for the contour length is lost. This holds for every bounded f with uniform norm at most 1, including functions selected at different N, and no dynamics or regularity beyond one bounded physical area expectation enters. In particular the normalized translation-averaged Wilson holonomy probability laws converge weakly to the genuine Haar conjugacy-class distribution, not to a smooth classical connection law. It also gives a sharp counting restriction: if c is a fixed non-Haar contrast on M marked loops with distinct markers, then M c²/9 ≤CN/a_*; only O(N), not Θ(N³), can meet it. For mutually edge-disjoint macroscopic loops of length at least aN, the stronger sum over all their traversed edges gives M≤9C/(a a_* c²), bounded independently of N.

In a fixed regular compact classical AB connection with bounded curvature, choose a small rectangular contour of fixed positive material size such that throughout a subchart its holonomy stays in a fixed sufficiently small conjugacy-invariant neighborhood of the identity. This is possible by the actual smooth connection holonomy estimate as contour size decreases, using a positive but N-independent choice of radius. The indicator of that neighborhood has expectation (or a smooth bounded approximate indicator has mean) close to one on the desired smooth holonomies, while its Haar mean can be arbitrarily small. If such macroscopic physical Wilson measurements were to recover the smooth connection on a positive fraction approaching one, their translation average could not have the limit just proved. The same contradiction is visible already in the fundamental normalized character. This excludes an ordinary absolute fixed-size fixed-Planck simultaneous area-and-bare-Wilson classical connection limit on a spatial open region, irrespective of the existence of singular high-spin tails. It is not merely a statement about too-fine unresolved microscopic loops. The result does **not** prove that metric-only coarse gravity states are impossible, or that every physically dressed/renormalized Wilson observable must be the original multiplication operator. Its physical content is to identify which measurement structure a successful continuum construction must actually change or replace by a demonstrated derived coarse algebra.

## 2. A volume-limited family cannot even reduce the full signed source energy width

At each vertex use the true two elementary squares p,q of the earlier Lorentzian vacuum calculation, and let their local target t_v include the two absent central star edges in their spin-zero state. The four actual half-spins at the vertex occupy x+,x−,y+,z+; the state pairs p and q in separate singlets. By a permutation of physical spatial axes and half-spin labels the unshifted signed volume-square on this invariant state is the same Q₀²=48 as in [the explicit two-intertwiner calculation](hll-actual-born-geometry-scalar.md). Therefore its actual vertex volume is v₀=ν48^{1/4}>0. The additional fixed empty star edges make this eigenvalue independent of every exterior state, even if other vertices have nonzero volume. No global gap for the arbitrary-valence AL volume operator is needed.

Use the normalized gauge-invariant local partial isometry B_v from the local vacuum pattern to this target on its fixed finite patch; it is zero on the orthogonal complement of the local vacuum. Its initial and final projections P_s and P_t are orthogonal, and P_t≤ν_v/v₀ as a positive quadratic form, since that exact spectral eigenvalue has been selected. Use the bounded Hermitian combination A_v=e^{iθ}B_v+e^{-iθ}B_v† with the phase calibrated to the computed m₀, so compression of i[H,A_v]/ℏ to the larger genuine vacuum patch is γ=2m₀/ℏ>0 as before. Including the additional absent central edges in its patch does not change the vacuum matrix element, and the local word/wider vacuum patch radius may be enlarged by a fixed constant. Thus the earlier regularity estimates and area-density error continue to hold unchanged, merely with adjusted fixed constants.

Partition all vertices into at most a fixed number of classes so that within each class these finite patches have disjoint edge factors. This is ordinary bounded-degree coloring of the conflict graph and does not color-cut the original H. For a class with M centers set L=Σ B_v. Different local operators commute (also with each other's adjoints). The exact finite algebra gives
    [L†,L]=Σ(P_s−P_t)≤M I.
If the **whole physical spatial volume** expectation satisfies ⟨Σ_v V_v⟩≤C_V, use Cauchy–Schwarz for the lowering direction (allowing maximal correlations):
    ||L† Ψ||² ≤ M Σ ||B_v† Ψ||²
                =M Σ⟨P_t,v⟩ ≤ M C_V/v₀.
The exact commutator then gives ||L Ψ||²≤M(C_V/v₀+1). Summing over the bounded number of classes and dividing by N³ proves simultaneously
    ||Abar Ψ||≤C N^-3/2,    Abar=N^-3 Σ_v A_v,
    |⟨Abar⟩|≤C N^-3/2,   σ(Abar)≤C N^-3/2.
Neither a classical concentration hypothesis for volume nor a uniform lower gap for all its nonzero eigenvalues is needed.

Now also assume fixed total physical area as above and the explicit tame local moment regularity M_N=o(N²) at this slice, precisely the W^{16} averaged moment used to bound the unbounded actual source words in the earlier theorem. The same local vacuum decomposition gives
    ⟨i[H,Abar]/ℏ⟩ = γ+o(1).
If the state has finite H variance, the independent uncertainty inequality for that actual self-adjoint H and bounded Abar, on their demonstrated common weighted domain, reads
    |⟨i[H,Abar]/ℏ⟩| ≤ 2 σ(H) σ(Abar)/ℏ .
Hence σ(H)≥c₀ N^{3/2} for sufficiently large N, with c₀>0 depending on the fixed parameters and volume bound but not on the microscopic correlations. An infinite H variance cannot improve this conclusion. Unlike the earlier vacuum/ring central limit, this is a universal **lower bound in the entire specified regular fixed-area and fixed-volume state class**. A coherent or entangled dressing with bounded geometry and these regular local moments cannot provide a bounded energy spread in the actual signed physical generator. This does not imply that a spectral projection possesses controlled moments, or establish any global energy gap; singular high-moment states remain a distinct possibility for a metric-only coarse construction.

For entire qualifying fixed-time histories the integrated commutator argument makes the necessary normalization even sharper. If Abar_N area, overall true physical volume, and integrated M_N=o(N²) remain controlled, then for a proposed multiplicative source Z_N>0
    [⟨Abar(T)⟩−⟨Abar(0)⟩] = Z_N[γ T+o(1)]
while the volume budget controls both endpoint values by O(N^-3/2). Thus Z_N=O(N^-3/2) at any fixed T>0, strengthening the area-only O(N^-1) condition. No constant rescaling of the original physical dust-unit H, such as using its bare ring energy width for units while keeping the old proper time, is justified by this inequality. Its purpose is to constrain a candidate actual scale bridge. The prior bounded local regularity argument also shows a simple such multiplicative scaling cannot transmit fixed-distance retarded bare probes in this tame class.

## 3. What is and is not required of a viable continuum construction

The bare Wilson statement rules out circumventing the ordinary absolute area/connection reconstruction just by entangling intertwiners or taking high-spin tails: exact Haar integration on a single truly empty edge survives every such correlation. But a physically defined coarse, dressed or relational connection observable need not be this bare product and must be derived with its actual algebra and clock dynamics. The variance inequality separately says any metric-only fixed-volume construction in the old tame source cannot hold a narrow absolute physical energy band; it does not assume that the physical relevant effective source is a bare multiplicative renormalization. These two conclusions specify where the next constructive attempt must differ while leaving open singular high-moment geometric states, truly derived coarse observables and a joint semiclassical scale. None of those is claimed already solved by an obstruction.

The Lean leaf checks the counting inequalities and the exact raising/lowering norm budget. The group-integral identity, partial-isometry algebra on the actual physical factors, AL volume spectral comparison and relational energy estimate are analytic.
