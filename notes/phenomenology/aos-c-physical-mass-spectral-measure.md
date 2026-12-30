[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact source AOS c sector: continuous mass spectral transform and a physical shell-preparation bound

Primary source arXiv:2306.06090, https://arxiv.org/pdf/2306.06090, Eqs.(2.7),(3.7),(3.9),(3.12),(4.1),(5.1)–(5.4). The source uses generalized Ω_c mass eigenstates and their delta normalization. The previous b-sector packets distinguished the counting-Hilbert spectral shell construction from source's different continuous growing-dual rigging. This packet completes the other geometric sector explicitly for the genuine ε̃_c=2 superselection offset, deriving an exact unitary spectral transform and a controlled standard-RAQ mass-preparation bound. No claim about other offsets or a time observable on a semibounded mass spectrum.

## 1. Exact positive-orientation Ω_c and self-adjoint realization

The source positive sector μ̃_c=2(n+1), n=0,1,…, has ω_c=1/4 and f± away from the lower endpoint equal to 4 sqrt((n+1)(n+1±1)). Thus directly in the source counting basis,

    (Ω_c ψ)_n = i[sqrt((n+1)(n+2)) ψ_(n+1)
                    −sqrt(n(n+1)) ψ_(n−1)].

The lower term is zero at n=0. The label p̃_c=2γ(n+1) follows from Eq.(2.7). This is the actual c-sector Jacobi action, with twice the b-factor, not a continuum differential approximation. Rephase the basis e'_n=(-i)^n e_n and the matrix becomes real symmetric Jacobi with positive off-diagonal t_n=sqrt((n+1)(n+2)). Its finite-support symmetric operator is essentially self-adjoint. An elementary analytic-vector proof is available: applying Ω_c to a vector supported at n≤N raises support by at most one and has norm bounded by 2(N+2) times the vector norm by the two shift terms. Iteration on any finite-support vector yields a constant times 2^k (N+k+1)!/(N+1)!, so the analytic-vector series Σ t^k||Ω_c^k ψ||/k! converges for every sufficiently small nonzero |t|. The finite-support vectors are dense, and Nelson's analytic vector theorem gives essential self-adjointness. Alternatively the usual Jacobi Carleman test uses Σ 1/t_n=∞. No boundary condition at infinity enters.

## 2. Exact unitary boost on the disk

Use the Bergman space of analytic functions on the open unit disk with area product d²z/π. The functions f_n(z)=sqrt(n+1) z^n form an orthonormal basis. This identifies the original counting space unitarily with that Bergman space. Define K_-=∂_z and K_+=z²∂_z+2z on polynomials; their displayed matrix entries are respectively sqrt(n(n+1)) lowering and sqrt((n+1)(n+2)) raising. Therefore the original source action is precisely

    Ω_c=i(K_-−K_+),   −iΩ_c=(1−z²)∂_z−2z.

For real t put C=cosh t, S=sinh t and define disk Möbius maps φ_t(z)=(C z+S)/(C+S z). Their analytic derivative is φ'_t(z)=(C+S z)^−2 because C²−S²=1. The operator

    (U_t f)(z) = (C+S z)^−2 f(φ_t(z))

is a unitary group on the Bergman space: its weight is exactly the analytic Jacobian factor and area change-of-variables cancels its squared modulus. The maps satisfy the additive group law and their Jacobians compose accordingly. Strong continuity follows first densely on polynomials (on compact t intervals φ'_t uniformly bounded throughout the disk) and then on the full space by unitarity. Differentiation at t=0 on the common polynomial domain gives the original −iΩ_c. Essential self-adjointness above identifies this exact group with e^(−itΩ_c).

For the actual lowest triad state e_0=f_0=1, the cyclic correlation is the constant term

    <e_0,U_t e_0> = sech²(t).

The spectral measure is determined by its characteristic function. Direct absolutely integrable Fourier inversion, using x=e^(2t) and the Euler beta integral, gives

    ∫_R e^(iλt) sech²(t) dt
      = 2 ∫_0^∞ x^(iλ/2) /(1+x)² dx
      = 2 Γ(1+iλ/2)Γ(1−iλ/2)
      = πλ/sinh(πλ/2).

The last equality follows from Γ(1+iy)=iy Γ(iy) and the gamma reflection formula. Thus the exact normalized cyclic spectral measure for Ω_c is

    dν(λ)= w(λ)dλ,
    w(λ)= λ/[2 sinh(πλ/2)] (λ≠0),   w(0)=1/π.

It is smooth strictly positive on the real axis, with both signs and no singular component. The cyclic state generates every basis vector by polynomials in Ω_c since each off-diagonal Jacobi coefficient is nonzero. Therefore this is the full absolutely continuous, multiplicity-one spectrum R for the source's selected c sector, not merely its vacuum measure or essential spectral inclusion.

The orthogonal spectral transform of e'_n is the polynomial p_n(λ) determined by p_0=1 and

    λ p_n = sqrt((n+1)(n+2)) p_(n+1) + sqrt(n(n+1)) p_(n−1).

Equivalently p_n=P_n^(1)(λ/2;π/2)/sqrt(n+1) in the Meixner–Pollaczek convention where P_0=1 and (n+1)P_(n+1)=λ P_n−(n+1)P_(n−1). Orthogonality and completeness do not require assuming a classical polynomial-table formula: they follow from the cyclic spectral theorem and the explicit weight just proved. Multiplication of the transform by √w gives a unitary onto Lebesgue L²(dλ), in which Ω_c is multiplication by λ and the generalized eigenvectors have the source's δ(λ−λ') normalization (complex phase determined by rephasing convention). This directly substantiates that normalization at ε̃_c=2.

## 3. Mass normalization and exact controlled spectral preparation

The source mass is m=λ/L0. The lowest c triad test vector has actual mass spectral probability density

    w_m(m)= L0 w(L0 m).

This is distinct from writing a freely chosen physical coefficient ξ(m) with delta-normalized eigenvectors. Indeed if one writes source Eq.(5.1) with measure dm and uses the λ-delta-normalized vectors, then δ(L0m−L0m')=L0^-1 δ(m−m') gives the precise source factor 1/L0 appearing in Eq.(5.4). Such a normalization is entirely valid; it does not mean the spectral distribution of a specified kinematic vector is uniform.

The independently derived b-sector conventional counting-space shell alternative can now use this explicit c measure. Fix the same positive b offset a, assume d(m)=D m^-1/3 exactly on a sufficiently large positive mass interval or a real-analytic eventually nonincreasing choice with the same asymptotic, and first impose the source δ constraints as the direct reduction to prescribed δ_j(m). Then consider the b-fibre self-adjoint h_m and c direct integral with spectral measure ν. For a square-summable b test vector f and the e_0 c preparation, the regular ordinary local group-average norm on a compact region of positive masses is the sum over normalizable zero shells (ignoring the overall common group averaging normalization) of

    [L0 w(L0 m_j)] Σ_α |<u_(j,α),f>|² / |E'_(j,α)(m_j)|.

Here {u_(j,α)} are orthonormal at the shell, diagonalizing the derivative quadratic form inside the degenerate zero eigenspace, and E'_j are the branch slopes of h_m. This is the standard pullback of δ(E_j(m)) for transversal roots, not replacement of the source’s alternative weighted dual norm.

At any such shell m>large with d'≤0 the prior exact derivative identity gives

    |E'_j|≥ d(m)² a²/m.

The denominator's inverse is O(m^(5/3)) under the actual AOS large-mass law. Since w(L0m)=O(m exp(−πL0 m/2)), and the b-test overlaps in any orthonormal shell family are bounded in total by ||f||², each shell multiplicity contribution admits a polynomial factor times exp(−πL0 m/2). The previous actual MMO count N(m)=O(m log m) ensures the sum for m≥M of this estimate is finite, and in fact its exponentially tilted sum is finite for every exponent q<πL0/2. To see this, group into successive unit mass intervals; the number of shells counted with multiplicity per interval is at most the cumulative count at the right endpoint, O((m+1)log(m+1)); multiplying any fixed polynomial by exp[−(πL0/2−q)m] is summable. This is robust even with unknown individual shell spacing and degeneracies.

Thus the exact smallest c-label probe admits a positive, finite regular spectral shell-preparation norm in the entire high-mass tail of this standard alternative, with an explicit exponential upper bound. High-mass states are not forbidden: other c preparations or freely chosen mass spectral coefficients can populate that tail. Nor does the bound describe unbiased black-hole formation, an emission spectrum, or the probability distribution in the published continuous rigging. It is a precise result for one specified original-product preparation after the δ-reduction and standard spectral group averaging. A physical inner product not in this spectral class must specify its own preparation map.

Lean boundary: AOSCPhysicalMassSpectralMeasure.lean contains finite original link, polynomial recursion and boost denominator identities. The dense analytic-vector argument, unitary Bergman action, Fourier spectral inversion, cyclic spectral theorem, and shell-preparation bound are explicit analytic proofs separate from finite Lean checking.
