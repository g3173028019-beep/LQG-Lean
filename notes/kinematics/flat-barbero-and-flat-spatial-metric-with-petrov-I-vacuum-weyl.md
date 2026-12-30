[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Locally Euclidean spatial metric and identically flat real Barbero connection can coexist with an algebraically general, parity-sensitive vacuum Weyl tensor

The Schwarzschild construction left open whether its local Wilson blindness was just spherical time reversal of the same nonflat spacetime, with a spatial metric already encoding nonzero mass. Here both those qualifications can be removed **locally**. In the same oriented coordinate ball with exactly Euclidean q, compare time-symmetric Minkowski initial data to a second genuine analytic vacuum data set having F_A=0 everywhere. Every closed SU(2) Wilson holonomy in each is identity, yet the second vacuum's four-dimensional Weyl pseudoscalar is nonzero and its Petrov type is I near the center. No global asymptotically flat completion is claimed. The two full pairs (A,E) are not gauge equivalent: fixing the same Euclidean triad would forbid the required nonconstant rotation.

## Invert the flat-connection spin map, not the Einstein evolution

Fix signed real γ≠0 and the Euclidean Cartesian coframe in a ball. Then Γ=0, A=γK with K_ij real symmetric. A nondegenerate flat A locally equals g⁻¹dg with a local diffeomorphism g from the ball into SU(2). Conversely one can construct it by constructing the *inverse* coordinates first. Give SU(2) its bi-invariant metric with unit left-invariant vector fields X_i satisfying [X_i,X_j]=ε_ijk X_k, dual θ^i, and orientation θ¹∧θ²∧θ³. Look for a local analytic one-form α=Σ x_i θ^i solving

    dα=−*α.

Indeed evaluating this exact equation on X_i,X_j yields X_i x_j=X_j x_i. Taking an exterior derivative gives d*α=0, so Σ X_i x_i=0 because the left-invariant frame has zero divergence. Therefore M_ij=X_i x_j is symmetric and traceless. At a point where det M≠0, the component map X=(x_1,x_2,x_3) itself supplies local Cartesian coordinates on a new physical ball. Define q=Σ dx_i² on that ball; this is a **new Euclidean physical metric**, not the transported round group metric. The inverse g to the component map has

    g⁻¹ dg = Σ τ_i (M⁻¹)_ij dx^j,       K=(1/γ)M⁻¹.

Thus K is real symmetric in the fixed physical coframe and A=γK is exactly pure gauge throughout, not only to finite jet order. The tracefree inverse identity also gives σ₂(K)=det K tr(K⁻¹)=0.

## Local analytic existence and an explicit prescribed nonspherical jet

To avoid assuming an unverified spectrum on compact S³, solve **locally**. Take analytic Gaussian normal coordinates (z,x,y) near a point of SU(2) with metric dz²+h_AB(z,x,y)dx^A dx^B and oriented orthonormal coordinate directions aligned with X_1,X_2,X_3 at the center. Here x,y are temporary chart variables, not the three new physical component coordinates above. Prescribe on z=0 the two tangential components α_x=x, α_y=2y. Their tangential curl is zero and the tangential equation fixes α_z=0 there. Evolve the two mixed equations

    ∂_z α_A = ∂_A α_z − (*α)_(zA),

ogether with the divergence equation

    ∂_z(√h α_z)=−∂_A(√h h^AB α_B).

This is an explicit, determined, analytic first-order Cauchy–Kowalevskaya system with solved normal derivatives. The tangential equation propagates: the evolved 2-form dα+*α has zero mixed components and zero exterior derivative because d*α=0, so its tangential component stays zero. Thus the analytic solution solves the whole Beltrami equation on this curved group chart. This argument does not assert unrestricted Cauchy data for the curl operator. Related Euclidean surface compatibility appears in [Enciso and Peralta-Salas, Annals of Mathematics 2012, Theorem 3.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n1-p09-p.pdf); above the normal system is written for the actual group metric.

At the center α=0, so the derivative of the moving left frame contributes zero. The initial tangential derivatives and the evolved mixed/divergence equations give M=diag(1,2,−3) exactly there. This is invertible; after restricting to a ball, analytic inversion gives the advertised smooth physical fields. Nothing about existence of a nonconstant globally smooth first curl eigenform on the whole compact group is used.

## Actual ADM constraints and a nonzero spacetime pseudoscalar

In Cartesian indices define B_ij=ε_ikl ∂_k K_lj, the magnetic Weyl tensor on vacuum data up to orientation/K convention, and C_ij=cof(K)_ij. The full Maurer–Cartan equation of A reads B+γ C=0. For symmetric K the trace of B vanishes identically. Moreover (B_23−B_32,B_31−B_13,B_12−B_21)=div K−d(tr K). Because C is symmetric, all three momenta vanish; tracing gives σ₂(K)=0, hence the vacuum scalar constraint R(q)+(tr K)²−|K|²=0 also holds. No stress-energy or discarded derivative constraint has been inserted. Standard local vacuum Cauchy development (equivalently analytic Einstein evolution in a hyperbolic gauge with the constraints propagated) now gives a genuine Lorentzian vacuum solution near the initial ball.

The electric Weyl tensor in this convention is E=Ric(q)+(tr K)K−K²=σ₂(K)I−C=−C. Thus B=γE in this particular construction. At the chosen point the true K eigenvalues are (1,1/2,−1/3)/γ, and the real Weyl electric eigenvalues are (1/6,1/3,−1/2)/γ². They are distinct. The complex self-dual Weyl matrix E+iB=(1+iγ)E has three different eigenvalues, so the spacetime is Petrov I there, and by continuity on an open spacetime neighborhood. E:B=7/(18γ³) is nonzero. With either orientation convention the magnitude of the four-dimensional Weyl pseudoscalar is 56/(9|γ|³); even at |γ|=1 when the parity-even square can cancel, this invariant still certifies nonflatness.

The Minkowski comparator on the very same Euclidean q has K=0, Γ=0 and A=0, hence zero E and B. By construction every ordinary closed spatial Wilson holonomy in the second q equals that in Minkowski, and all purely metric measurements agree, despite the inequivalent spacetimes. Real-center (no electric phase) Gauss-projected Hall packets centered on the two spatial A also coincide exactly on every finite graph in the ball. Paired holonomy–triad probes, suitable spinor couplings or subsequent normal evolution are additional data, not a contradiction. The interpretation is local information loss of the chosen restricted observables. It is not a refutation of a paper or of the canonical full phase space; for the slicing distinction of the real connection see [Samuel, gr-qc/0005095](https://arxiv.org/abs/gr-qc/0005095).

**Native vs analysis.** ALBarberoFlatBeltrami explicitly builds the nine curvature-curl and cofactor components of a general symmetric K and its arbitrary three first derivatives. It proves that actual flatness implies the scalar and all momentum constraints, recovers the full Weyl electric matrix algebra, and checks the unequal nonzero tidal witness and exact squared sum. The group Beltrami construction, CK analytic local existence, inverse-function step, spacetime Cauchy development and Petrov conclusion are analytical, not a new all-PDE Lean theorem.
