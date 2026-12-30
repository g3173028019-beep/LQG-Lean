[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual positive longitudinal background coefficient: unique self-adjoint closure, trivial kernel

This is the homogeneous coefficient C in the *full coupled signed* massive longitudinal source, not a solution of the signed full-domain problem by itself. It enters the exact ultraviolet obstruction in `hybrid-inflaton-original-signed-uv-rigidity.md`. Use the ordering of Fernández-Méndez, Mena Marugán & Olmedo, [arXiv:1307.5222v2](https://arxiv.org/abs/1307.5222v2), Eqs. (48), (51)–(52), and the project's fixed normalized coefficients in `hybrid-inflaton-original-mixed-source-square.md`. Take the given positive nonzero volume semilattice, m>0, γ≠0, G_N>0, and scalar momentum p∈R. All statements concern the actual infinite lattice and scalar real line.

## The true differential-difference operator

Write b=B(V)>0 for the exact inverse-volume sequence, V_n comparable to 1+n and b_n comparable to (1+n)^−1, including the finite lower end. The actual Hermitian nearest-neighbor Λ₀ has hops of size O(1+n). The factorization on the finite volume × compactly supported smooth scalar-momentum core is

    C₀^pos = 4πG_N K†K,     K = L b^(4/3),
    L = (2/γ) Λ₀ p + i m² V² ∂p.

Here the dagger is the formal adjoint in ℓ²_n L²_p, not a self-adjoint domain assumption. In this note C₀^pos denotes this positive coefficient on its core, **not** the signed homogeneous constraint usually called C₀. In row n, K has derivative coefficient iA_n, A_n=m² V_n² b_n^(4/3)>0 comparable to (1+n)^(2/3). The two offsite coefficients are p B_nj with B_nj=(2/γ)(Λ₀)_nj b_j^(4/3)=O((1+n)^(-1/3)). There is no lower lattice-boundary condition to invent: nonexistent lower hops are exactly zero.

## Positivity of the genuine maximal weak realization and essential self-adjointness

Let g and f be in the original homogeneous Hilbert space with K†K g=f in distributions tested on the core. The n-th row has the form −A_n² g_n″ plus first derivatives of nearest-neighbor components with polynomial-in-p coefficients, and at most second-neighbor zeroth-order terms of polynomial growth. Thus g_n is locally H¹: on a bounded p interval the right side after solving for g_n″ is locally H^−1 because g_j,f_j are locally L². The elementary one-dimensional interior inequality follows by cutting off and applying (1−∂²)^−1 to an H^−1 right side on the line; derivatives of the smooth cutoff times an L² function are also in H^−1. After this for all n, the row gives H²_loc. The same construction on unit intervals [h,h+1], using smooth translates with support in [h−2,h+3], gives a bound for ||g_n′|| on the unit interval by a fixed polynomial in 1+n+|h| times the summed L² norms of nearby f_n,g_(n±0,1,2) on the enlarged interval. Indeed all row coefficients, their first p derivatives and the reciprocal A_n² are polynomially bounded, and the cutoff and (1−∂²)^−1 norms are uniform under translation. Consequently (1+n²+p²)^−j Kg is square integrable for j sufficiently large. This preliminary weak regularity avoids integrating by parts on an unproved global domain.

For fixed sufficiently large integer j use χ_R(n,p)=(1+(n²+p²)/R²)^−j, R≥1. Neighboring weight ratios stay bounded above/below independently of n,p,R. The logarithmic derivatives give

    A_n |∂p χ_R²|/χ_R²  ≤ C_j (1+n)^(2/3)|p|/(R²+n²+p²) ≤ C'_j R^(−1/3),
    |p B_nk| |χ_R²(k,p)−χ_R²(n,p)|/χ_R²(n,p)
       ≤ C_j |p|(1+n)^(2/3)/(R²+n²+p²) ≤ C'_j R^(−1/3)   for |k−n|=1.

The estimates include bounded n by increasing constants. Testing the weak equation against χ_R² g is legitimate by first using smooth compact p and finite n cutoffs; for fixed R the weighted local regularity bound just shown controls all boundary errors after enlarging j, and passing the cutoffs to infinity gives the following scalar identity. More explicitly one can first test with finite smooth cutoffs multiplying χ_R²g, using H²_loc in each retained row. The extra commutators occur on escaping unit boundary collars, with at worst polynomial coefficients times χ_R², Kg and g on neighboring rows; choose j above the local polynomial bound so they tend to zero by Hilbert tails. Therefore

    Re ⟨χ_R²g,f⟩ = ||χ_R Kg||² + Re ⟨Kg,[K,χ_R²]g⟩,
    |⟨Kg,[K,χ_R²]g⟩| ≤ C R^(−1/3)||χ_R Kg|| ||χ_R g||.

The first identity uses the actual nonlocal lattice commutator, not a local product rule ignoring neighbor shifts. In particular the real quadratic form of this maximal weak graph is nonnegative: bound the right side below by −C'R^(−2/3)||g||² and let R→∞. More strongly, in either deficiency equation f=±ig (or any fixed nonzero imaginary multiple), the real part on the left vanishes, so ||χ_R Kg||≤C R^(−1/3)||g|| and Kg=0. The equation then forces g=0. The densely defined symmetric K†K has zero deficiency spaces and is essentially self-adjoint on the stated core. Its unique closure is the nonnegative realization; this argument applies *to the coefficient C*, not the full, indefinite coupled constraint.

## No physical homogeneous zero vector of K or C

If Cg=0 in the self-adjoint domain, the same weighted inequality gives Kg=0 locally and globally as a distribution. Put y=V b^(4/3)g. This is an L²_p(ℓ²_n) vector because V b^(4/3) is bounded. T=V^−1 Λ₀ V^−1 is a bounded self-adjoint matrix: real-spectrum Hermitian two-shift with uniformly bounded entries (in fact O(1/(1+n))). The true equation becomes

    i m² y′(p)+(2/γ)p T y(p)=0.

It gives y∈H¹_loc(R;ℓ²), and multiplication by exp(−i p² T/(γ m²)) yields a constant vector in p. Its norm can be square integrable on the whole scalar momentum line only if that vector is zero. Since V b^(4/3) has no zero diagonal entries, g=0. Thus ker C=0, with no assertion of a gap above zero. This uses the massive matter derivative, full p line and nonzero original lattice orientations; do not transfer it by fiat to m=0, finite scalar boxes or an inequivalent ordering.
