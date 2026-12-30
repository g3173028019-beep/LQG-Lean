[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No anisotropic diagonal homogeneous flat co-triad escapes the true nearest-neighbor nested scalar obstruction

The previous genuine high-spin mixed-parity microlocal exclusion applied near the isotropic regular Minkowski point, where one actual nested scalar bracket is nonzero. One could worry that changing only the three positive homogeneous anisotropic metric moduli might eliminate that obstruction. It does not: an exact, fully anisotropic directed-edge Hessian calculation gives three explicit quartic numerators. They have **no common zero at any positive diagonal homogeneous co-triad**. Combining this with the already justified microlocal calculus of the actual AL root and original full scalar gives an exclusion on a neighborhood of this entire family, not just an isolated isotropic point. Each compact subfamily has a uniform finite-direction obstruction and the same t^(7/2) first-energy lower scale at fixed detector probability. Nonorthogonal material axes and general curved data are not classified.

## All three actual local Hessians at arbitrary anisotropy

Use the original finite periodic cubic graph with n≥8, Λ=0, β>0. Hold all edge holonomies at I. The homogeneous physical normalized centered flux matrix is P=diag(yz,zx,xy) with x,y,z>0, giving actual coframe E=diag(x,y,z). The normalized scalar F=E_scalar+a_β L, a_β=−2(1+β²)/β²≠0, uses the full original two-K Lorentzian insertion as in the earlier isotropic calculation. These homogeneous flat data satisfy Gauss, the signed scalar and vectors at every vertex: the curvature plaquettes vanish, homogeneous K' variation vanishes by the signed discrete curl, and Λ=0. These are precisely actual classical regular constraint-zero configurations.

At fixed identity holonomies the true local algebraic coframe is sqrt(det P) P^(-T). At P=diag(p_x,p_y,p_z) with V=xyz, writing X for the centered momentum variation, its derivative is

    dE_i^a[X]=E_i δ_ia tr(P^(-1)X)/2 − V X_ai/(p_i p_a),
    (p_x,p_y,p_z)=(yz,zx,xy).

The actual link variation contributes half to each of its incident centered cells. In the original Euclidean scalar connection derivative, oriented transverse plaquette face contributions to the link flux pulse are weighted by the actual E_i (x,y,z), not a common isotropic weight. The K'=bracket(total Euclidean scalar,total volume) at identity holonomies is the same signed curl bilinear in the cell coframes, with the actual adjacent-end average. At this homogeneous point the first derivative of K' is zero and the second uses the two coframe differentials in both orders; terms with the second coframe differential multiply a curl of a constant and vanish by the antisymmetrized clover sum. Therefore the previous rational finite replay extends exactly: for the actual original K' Hessian, contract its two coframe variations against the signed clover edge coefficients s t orientation/8 and the adjacent-end factor 1/4, including both orders. All factors are evaluated with P=diag(yz,zx,xy), not a coordinate relabel onto an isotropic regulator.

The companion script canonical-anisotropic-flat-master-jet.py performs this exact symbolic directed-edge replay with three independent positive symbols and rational arithmetic, and checks all three polynomial identities. This is not a numerical fit or a Taylor expansion in anisotropy. Write q=(x,y,z), U=d_P Y_v[P^(v)], A^(i)=d_P Y_v[P^(v+e_i)]; the opposite offset gives exactly the same A^(i). Every off-diagonal component vanishes. The entries are

    U_jj=[q_j(q_k^(−2)+q_l^(−2))−5/q_j]/256      ({j,k,l}={x,y,z}).
    A^(i)_ii=[9q_i(q_j^(−2)+q_k^(−2))−10/q_i]/2048    ({i,j,k}={x,y,z}),
    A^(i)_jj=−[q_j/q_k²+2/q_j]/256                (j≠i, k remaining).

At x=y=z=1 the formula returns the earlier U=−3I/256, A^(x)=diag(1,−3,−3)/256.

Only two momentum Hessians survive the nested scalar bracket at this flat classical point, as before. Their coframe-weighted quadratic is Q_E(M)=Σ_cyc E_k e_k·(M_i×M_j), so for diagonal M its value is z M_xx M_yy + x M_yy M_zz + y M_zz M_xx. Thus for w=v+e_i the nested bracket in the previous normalization, up to a common orientation sign, is

    {{F_v,F_w},F_w}/(g² a_β)
       = 2 Q_E(A^(i)) − Q_E(U+A^(i)) + Q_E(U) + Q_E(A^(i)).

All actual neighboring and homogeneous flux derivatives entering this expression precede the restriction to h=I; it is not a Poisson bracket computed purely on a homogeneous truncated phase space. Restoring the common physical scalar prefactor changes only the common nonzero factor. Write a=x²,b=y²,c=z² (distinct from a_β). The exact replay yields the three cyclic numerators

    N(a,b,c) = 7a²b²+7a²c²+10b²c²−26a²bc−47ab²c−47abc²,
    B_x = N(a,b,c)/(262144 (xyz)^3),
    B_y = N(b,a,c)/(262144 (xyz)^3),
    B_z = N(c,a,b)/(262144 (xyz)^3).

For isotropic q_i=1 this is −96/262144=−3/8192, confirming the previous signed nested form. The calculation preserves the graph anisotropy and does not assume equality of the three physical co-triad lengths.

## Algebraic nonvanishing on the whole positive diagonal family

The second and third arguments of N are interchangeable. Thus the set of three required zeros is unchanged by sorting a≥b≥c>0. But

    N(a,b,c)−N(b,a,c)=3c(a−b)[7ab−c(a+b)].

For a>b the latter is strictly positive, since ca≤ab and cb≤ab imply the bracketed factor ≥5ab>0. So three zero numerators require a=b. The remaining difference then simplifies to

    N(a,a,c)−N(c,a,a)=3a²(a−c)(6c−a).

If a=c, direct substitution gives N(a,a,a)=−96a⁴<0. Otherwise the required difference forces a=6c, and direct substitution gives N(6c,6c,c)=−7776c⁴<0. Hence the common three-way zero is impossible for every a,b,c>0. These identities and the sorted contradiction are proved in the focused leaf CubicDustAnisotropicFlatKernel. Its rational algebra can be repeated verbatim over real positive variables (only field and order arithmetic was used); the physical calculation is over real co-triad symbols.

This is not the assertion that a given single neighbor bracket never vanishes: its numerator can change sign with anisotropy. The choice of obstructing neighbor can change within the family. On every compact s⊂(0,∞)³ of q's, the maximum absolute value of the three bracket symbols is a continuous strictly positive function and has a positive minimum. In particular the conclusion is stable under sufficiently small general perturbations of the underlying regular full graph phase-space configurations, even though those perturbations need not remain homogeneous or diagonal.

## Unmodified quantum consequence, independent of spin-parity support

Use the actual mixed-parity microlocal proof in canonical-dust-mixed-parity-flat-microlocal-exclusion.md. At each point of this compact family and its gauge orbit, at least one of the THREE genuine distributional nested scalar words

    P_(i,t)=(it)^(-2)[C_(v+e_i),t,[C_(v+e_i),t,C_v,t]]

has nonzero principal. They all annihilate a Gaussian exact zero distributionally because each actual closed scalar does; no strong product domain assumption is used. Their smooth local substitutes are order-zero semiclassical pseudodifferential operators microlocally, by the established exact finite-spin cap and local spectral replacement of the original nonsmooth AL roots at all relevant regular geometries. Consequently the multi-symbol denominator Σ_i |p_i|² is strictly positive on a neighborhood of the compact family. Use the parametrix with three components, for example the initial inverse row a_i=χ overline{p_i}/Σ_j|p_j|², then iteratively cancel the ordinary lower-order symbol residual. Equivalently a finite partition into single-symbol elliptic neighborhoods gives the same result. After replacing back to the ACTUAL original words on the left, every detector A_t supported in that neighborhood admits

    A_t = Σ_i B_(i,t) P_(i,t) + O(t^∞)

as a distributional identity with bounded negligible error on arbitrary Hilbert input. The support and constants may be chosen uniformly on each fixed compact shape set. The scalar form polar-pairing bound on each of the finite three words is exactly the earlier first-energy estimate with C_{v,t}=√t C_{v,1}, fixed microscopic Planck and Λ=0. Therefore

    ||A_t P_ker(H_G)|| = O(t^∞),
    ||A_t ψ|| ≤ C t^(−7/4) √E_G(ψ) + O(t^∞)||ψ||.

This says that the true normalizable Gaussian kernel, and hence any common Gaussian/Brown kernel, cannot have high-spin microlocal concentration around ANY positive diagonal homogeneous flat configuration, with unrestricted parity interference. The same result holds around its eight flat-center twists on the torus, since the original scalar and volume words are exactly unchanged by these noncontractible center cut symmetries (as proved in the prior Wilson-vacuum construction), and one conjugates the actual detector by the unitary twist. It does not contradict the eight large-volume common near-zero preparations: those are strictly positive low-energy sequences, not exact normalizable kernels, and their actual energies need not violate the lower t^(7/2) scale.

**Verification boundary.** The script exact-symbolic replay verifies all three directed-edge matrix and quartic numerator identities. CubicDustAnisotropicFlatKernel proves the polynomial noncommon-zero argument over Rat. The actual original HLL symbol normalization, extension to real positive shapes, multi-symbol elliptic inverse, and true first-form energy result are the analytical argument above. This does not establish anything at finite low spin, on arbitrary nonorthogonal homogeneous lattice metrics, or on an arbitrary curved regular classical constraint zero. It is not a proposed refutation of a paper or of the continuum constraint algebra.
