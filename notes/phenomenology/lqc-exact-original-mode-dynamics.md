[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact physical norm, volume transition amplitudes, and the actual scalar-clock connection

This closes the normalization and off-diagonal dynamics left open by the [complete frozen spectrum](lqc-exact-instantaneous-spectrum.md) of H(φ)=Θ+δN² on K=ℓ²(1/n), δ=q exp(2aφ)>0. The differential representation came from the full original [Ashtekar–Singh rows](https://arxiv.org/pdf/1108.0893). The following formulas are for every pair of physical indices; they do not set all other modes to zero or replace the time evolution by decoupled oscillators.

## 1. Why a flat sine norm is wrong, and the correct answer

Let D=δ+4c², m=4c²/D; use the parameter convention for complete elliptic integrals, K=K_par(m), K'=K_par(1−m), L=2K/√D and B=2K'/√D. Set τ=πB/L, Q=exp(−τ). For the real sine preparation χ_j(b)=sin(jθ(b)), θ(b)=πy(b)/L, let u^(j) be its original f_n/n inverse as before. Its true auxiliary norm squared is exactly

    w_j=||u^(j)||_K²=j coth(jτ),     e_j=u^(j)/√w_j.

Proof: extend the actual odd sine boundary data χ=Σ b_n sin(nb) harmonically into the upper half unit disk, with zero trace on its diameter. Its Dirichlet energy is (π/2)Σ n |b_n|²=(π/2)∥u∥²_K, by sine orthogonality and the explicit extensions r^n sin(nb). The optical coordinate analytically continues there: with z=exp(ib), choose the branch of dw=db/√A giving positive real derivative on the circular arc, A=δ+4c²sin²(b/2). Its squared derivative is dz²/[c² z(z−h)(z−1/h)] where 0<h<1 and h+1/h=(δ+2c²)/c². Hence w'=0 nowhere in the open upper half-disk. The arc maps monotonically to [0,L]. On the positive diameter from z=1 down to h, w is vertical from zero; on h→0 it is horizontal; on 0→−1 it is vertical. The branch singularities at h,0 are integrable square roots. Along the negative diameter the height is ∫₀∞dv/√(δ+4c²cosh²(v/2))=B by t=tanh(v/2). The boundary image therefore runs once around the rectangle of sides L,B (all four pieces are strictly monotone with the square-root endpoint continuations). The argument principle, or the conformal mapping of this Jordan quadrilateral, proves a bijection; no omitted inside branch point contributes. The harmonic extension becomes sin(jπy/L) sinh(ν_j(B−v))/sinh(ν_j B), ν_j=jπ/L. Integration of the bottom Dirichlet-to-Neumann flux gives energy (Lν_j/2)coth(ν_j B). Multiplying by 2/π gives the stated true w_j. The other three sides represent zero on the physical half-disk diameter, so a Neumann top would give an incorrect result.

## 2. Explicit original volume matrix for *all* pairs

The original N² is −∂b². On functions of θ it equals −a(θ)∂θ²−a'(θ)∂θ/2, where a(θ)=(∂bθ)². The inverse elliptic-amplitude formula and the real quarter-period shift of dn give

    a(θ)=π² dn²(Kθ/π | m)/(4K²(1−m)).

Indeed u=K(1−θ/π), A=D dn²(u|m), and dn(K−z)=sqrt(1−m)/dn(z). By the [Jacobi Fourier identity, DLMF (22.11.13)](https://dlmf.nist.gov/22.11#E13), using dn²=1−m sn², the coefficients in a₀+Σ_{n≥1}a_n cos(nθ) are

    a₀=π² E_par(m)/(4K³(1−m)),
    a_n=H n/sinh(nτ),   H=π⁴/(4K⁴(1−m)),  n≥1.

Here E_par is the complete elliptic integral of the second kind, not a constraint spectral value. Applying the actual operator to sin(jθ), expanding sine products, and retaining the reflected negative sine indices gives raw sine output coefficients

    C_jj=j² a₀,
    C_ij=(j/4)[(i+j)a_|i−j|+(i−j)a_(i+j)],  i≠j.
    M_ij=〈e_i,N²e_j〉_K=C_ij √(w_i/w_j).

Each sine series converges in weighted Hilbert norm by its exponential Fourier decay at every δ>0. The diagonal is exactly the previous Hellmann–Feynman expression dλ_j/dδ. To check reciprocity and all off-diagonal signs independently, take i>j and x=Q^i<y=Q^j, d_-=y²−x², d_+=1−x²y². Then C_ij=j C(1/d_-+1/d_+), C_ji=i C(1/d_-−1/d_+) with C=H(i+j)(i−j)xy/2>0. Since d_+−d_-=(1−y²)(1+x²)>0, **both entries are strictly positive for every pair**. Also d_++d_-=(1−x²)(1+y²), so w_i C_ij=w_j C_ji. Thus the normalized matrix M is real symmetric, with no missing volume-selection blocks. This asserts actual matrix elements in the instantaneous energy basis, not that N² changes its eigenvalues in its own volume basis.

## 3. Full coupled dynamics and the non-integrably small past coupling

Choose the smooth real normalized eigenvectors e_j above (this fixes their signs). For i≠j, differentiating the original eigenvalue equation gives the *actual* scalar-clock basis connection

    Γ_ij=〈e_i,∂φ e_j〉_K=2aδ M_ij/(λ_j−λ_i),   Γ_jj=0.

It is real skew-symmetric. Therefore on smooth Cauchy solutions the exact joined equations for the amplitudes h_j=〈e_j,u〉 are

    (∂φ+Γ)² h+diag(λ_j)h=0.

For example start with smooth angular data on a compact scalar-time interval: coefficient and inverse diffeomorphisms are smooth there; expansions and derivatives converge in the required weighted Sobolev norms. Alternatively project onto each single test eigenvector and interpret the equation weakly; no infinite matrix product on arbitrary ℓ² vectors is being presumed.

There is a particularly simple and measurable leading limit. For fixed i,j as δ↓0, K'→π/2, E_par(m)→1, τ→0. For each fixed n>0, a_n/a₀→2 and w_i/w_j→1. Thus M_ij/a₀→ij, including the diagonal: every finite fixed low-mode block of volume-square measurements has a rank-one leading matrix, **not** an assertion of one physical degree of freedom. Moreover δa₀/λ₁∼1/(cL), so on φ=−T the original nonadiabatic couplings obey

    lim_{T→∞} T Γ_ij(−T)=2ij/(j²−i²),       i≠j.

They vanish entrywise but not integrably over the entire past. Even a separated frozen spectrum thus does not justify neglecting these couplings in the zero-sector dynamics. In the far future δ→∞, every fixed off-diagonal coupling vanishes for this smooth basis. The formula does not by itself solve global Cauchy data or prove complete rigging; it supplies the full original matrix and the formerly missing leading long-range interaction.

**Verification.** `LQCExponentialOpticalModeNorm.lean` checks the exact conformal branch polynomial, height substitution, Dirichlet strip weight and arbitrary finite positive Gram. `LQCExponentialActualModeCoupling.lean` checks the angular sideband signs, both positive true row weights, physical reciprocity and limiting outer product for arbitrary mode pairs. The [preceding source-conjugacy leaf](lqc-exact-instantaneous-spectrum.md) checks every underlying original n row. Conformal mapping, Jacobi functions, and infinite-dimensional convergence are analytical arguments above. One independent sine quadrature at c=1.2, δ=0.85, i=1,j=3 gave M₁₃=0.5641489653497205 versus 0.5641489653497207 from the closed expression; this is a normalization cross-check, not the proof.
