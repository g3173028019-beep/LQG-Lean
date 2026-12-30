[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The complete instantaneous spectrum and volume-square expectation of the original exponential model

For the negative exponential coupled LQC constraint, the actual scalar equation is u''+H(φ)u=0 in K=ℓ²(1/n), with H(φ)=Θ+δN², δ=q exp(2aφ)>0, c²=12πG. The [previous arbitrary-grid two-sided estimates](lqc-kernel-matching-rayleigh-upper.md) established an inverse-square gap *order*. For this specific original operator the whole frozen-φ spectrum, eigenfunctions, and leading gap coefficient can be determined exactly, without varying the lattice length or using a Wheeler–DeWitt replacement. This uses the same [Ashtekar–Singh rows (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) as the zero-rigging work.

## Original discrete operator, not only the formal differential expression

Let χ(b)=Σ_{n≥1}(u_n/n) sin(nb), 0<b<π. The sine coefficients f_n=u_n/n obey ∥u∥²=Σn|f_n|². For every actual n≥1 the coefficient of H in this representation is

    (δ+2c²)n² f_n − c²[(n−1)²+(n−1)/2] f_{n−1}
                     − c²[(n+1)²−(n+1)/2] f_{n+1}.

In the lowest row the lower term vanishes, and for the original u it reads (δ+2c²)u₁−(3c²/2)u₂. Therefore H corresponds to −A χ_bb−(A'/2)χ_b with A=δ+4c²sin²(b/2), i.e. exactly −(√A ∂b)². At fixed δ>0 put y(b)=∫₀ᵇ ds/√A(s), L=y(π). The change is smooth, strictly monotone, with smooth odd reflection of y at either endpoint relative to its endpoint value. The Dirichlet eigenfunction is χ_j=sin(jπ y/L) for j=1,2,...; hence its original real volume amplitudes are

    u_n^(j)=(2n/π)∫₀^π sin(nb) sin(jπ y(b)/L) db,
    λ_j(δ)=(jπ/L)².

Indeed χ_j has a smooth odd periodic continuation at both endpoints, so u_n^(j) decreases faster than any inverse power. Finite truncation then converges in graph norm for the actual n² rows. These vectors are in the genuine positive self-adjoint form realization, not just formal transformed solutions. Completeness holds in the *actual* K norm: the full odd circle y-coordinate extended by reflection is a smooth bi-Lipschitz circle diffeomorphism after multiplication by π/L. Its pullback and inverse are bounded on H^(1/2) (e.g. directly by changing both variables of the circle Gagliardo kernel, since distances distort by fixed factors at fixed δ). The finite sine sums in that coordinate are dense. Distinct eigenvalues are simple and the corresponding u are K-orthogonal by self-adjointness. Equivalently the compact-resolvent property follows from the δN² lower bound and compact inclusion Dom N↪K. The evolving full constraint's spectrum is not this instantaneous discrete spectrum.

## Sharp coefficient, actual volume readout and time evolution

Write K_par(m)=∫₀^(π/2)(1−m sin²s)^(-1/2)ds (parameter m, not modulus). Taking m=4c²/(δ+4c²),

    L=2 K_par(m)/√(δ+4c²).

As δ↓0, the complete elliptic integral expansion [NIST DLMF §19.12](https://dlmf.nist.gov/19.12) with complement modulus sqrt(1−m) gives L=c^-1 log(8c/√δ)+O_c(δ|log δ|). In particular, for every fixed mode j in the scalar past,

    lim_{T→∞} T² λ_j(q exp(-2aT))=(πjc/a)².

As δ→∞, direct termwise expansion of the positive finite-interval integral gives L=(π/√δ)[1−c²/δ+(9/4)c⁴/δ²+O(c⁶/δ³)] and λ_j=j²[δ+2c²−(3/2)c⁴/δ+O(c⁶/δ²)]. The full frequency ladder and these asymptotics are not outputs of a fitted variational state.

Let J₃=∫₀^π [δ+4c²sin²(b/2)]^(-3/2)db. Differentiating the true eigenvector equation at δ>0 and pairing with its normalized eigenmode gives the actual volume-square readout (Hellmann–Feynman): ∥N u_j∥²/∥u_j∥²=dλ_j/dδ=λ_j J₃/L. The eigenvectors are differentiable in graph norm locally at positive δ by the displayed smooth coefficient formulas; the operator derivative is exactly N² on these states. In the past δJ₃→1/c: rescale b=√δ z/c and use sin(b/2)≥b/π on [0,π] to dominate by a constant times (1+z²)^(-3/2) up to the growing endpoint. Thus ⟨N²⟩_j∼(jπ)²/(c δ L³); the wall's share δ⟨N²⟩_j/λ_j∼1/(c L). In the opposite limit ⟨N²⟩_j→j². These are measurements in true instantaneous eigenpreparations, not claims about what an arbitrary evolved zero state occupies.

For the actual evolution use θ=πy(b,φ)/L(φ), v(φ,θ)=∂φθ|_b. Exactly,

    (∂φ+v∂θ)² h = (π/L)²∂θ² h,

including the 2v∂φθ and (∂φv+v∂θv)∂θ terms. Ignoring them would incorrectly diagonalize the *full* time-dependent constraint. Here v vanishes at both endpoints but is not identically zero for c,δ'>0: otherwise the normalized b-derivative of θ would not change, whereas the relative ratio of ∂bθ at 0 and π is √((δ+4c²)/δ) and varies with φ.

The targeted Lean 4.37.1 leaf `LQCExponentialExactInstantaneousSpectrum.lean` checks exact inverse sine coefficients, the true conjugacy in *every* physical row including the initial one, optical derivative cancellations, the volume-square derivative identity and the moving-clock residual. Completion/density, spectral identification and integral asymptotics above are analytic. No finite-dimensional cutoff is used to infer the operator's spectrum.
