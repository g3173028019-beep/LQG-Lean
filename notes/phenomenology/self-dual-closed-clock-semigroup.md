[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Closed self-dual LQC: actual high-volume scalar-clock Cauchy obstruction

This is the original massless-scalar model of Wilson-Ewing, arXiv:1503.07855, Eqs.(54),(56)–(64), https://arxiv.org/pdf/1503.07855 . The immediately preceding note establishes failure of symmetry of the source operator with respect to its reality conditions. Here we obtain an additional dynamical statement without assuming any particular repair or boundary condition at large volume. The signs of the printed Eq.(64) and the coordinate action deduced from Eq.(56) differ in the nearest-neighbor term; both alternatives obey the result below.

## 1. Freeze the actual stencil in the actual normalized representation

Let ν=ε+2n, n≥0, be the original positive superselection lattice. With c>0 defined by (54), pass to the genuine normalized basis using the isometry Ψ↦exp(cν^(2/3)/2)Ψ. Let T denote Θ in these orthonormal coordinates. Define

    A=3πGℏ²/16>0,  B=3ℓ_o(2πGℏλ_m)^(2/3)/8>0.

Away from the first two sites the five-term stencil is

    (Tu)_n=∑_{j=-2}^2 α_j(ν)u_(n+j),

where the actual coefficients, with σ=+1 for the printed (64) and σ=−1 for (56) acting on ket coefficients, are

    α_0(ν)=2Aν²,
    α_2(ν)=−A(ν+2)√(ν(ν+4)) exp[(c/2)(ν^(2/3)−(ν+4)^(2/3))],
    α_(-2)(ν)=−A(ν−2)√(ν(ν−4)) exp[(c/2)(ν^(2/3)−(ν−4)^(2/3))],
    α_1(ν)=σ B[ν(ν+2)]^(5/6) exp[(c/2)(ν^(2/3)−(ν+2)^(2/3))],
    α_(-1)(ν)=−σ B[ν(ν−2)]^(5/6) exp[(c/2)(ν^(2/3)−(ν−2)^(2/3))].

In particular α_±2=−Aν²(1+O(ν^(-1/3))), α_±1=±σ Bν^(5/3)(1+O(ν^(-1/3))). The functions are smooth for ν>4 and α'_j(ν)=O(ν), uniformly j. Indeed the derivative of each exponent difference is O(ν^(-4/3)) for fixed lattice shifts, while the unweighted second-neighbor and first-neighbor factors have derivatives O(ν) and O(ν^(2/3)), respectively. These estimates use fixed physical parameters and fixed ε.

Choose the actual lattice carrier i^n. The frozen complex symbol at ν=v is

    λ(v)=α_0(v)−α_2(v)−α_(-2)(v) + i[α_1(v)−α_(-1)(v)]
        =X(v)+iY(v).

It follows that X(v)=4Av²(1+O(v^(-1/3))) and
Y(v)=2σ Bv^(5/3)(1+O(v^(-1/3))). Unlike a small-angle limit, the choice π/2 eliminates all imaginary contributions from the second-neighbor terms exactly. The sign mismatch therefore cannot remove this nonreal part by cancellation. For sufficiently high v, X>0 and Y≠0.

## 2. Genuine finite-support high-volume quasimodes

Take v_N=ε+2N, L_N=floor(√v_N), and any nonzero real compactly supported smooth χ, with support contained in (−1,1). Let

    u_N(n)=C_N χ((n−N)/L_N)i^n,

where C_N is chosen so ||u_N||_2=1; by the Riemann-sum estimate C_N=Θ(L_N^(-1/2)). This is a finite-support state in the original core, using the actual reality-condition normalization. For each fixed shift j, subtraction of the carrier phase obeys

    ||u_N(·+j)−i^j u_N||_2 ≤ C / L_N,

by the mean-value bound on χ and the O(L_N) possible nonzero sites.

On the union of these supports, ν differs from v_N by O(L_N+1). By the derivative estimate, the difference between α_j(ν) and α_j(v_N) is O(v_N L_N), while |α_j|=O(v_N²). Therefore

    ||(T−λ(v_N))u_N||_2
       ≤ C(v_N L_N + v_N²/L_N)
       = O(v_N^(3/2)).

This is an analytical stencil estimate, not a numerical extrapolation. Since |Y|~2Bv_N^(5/3), the residual is smaller by O(v_N^(-1/6)) than the imaginary spectral scale. No claim that the complex λ are eigenvalues is needed. They are quantitative quasimodes.

## 3. Exclusion of every polynomially volume-weighted energy C0 semigroup

For any fixed real q define ℓ²_q by the norm

    ||x||_q²=∑_n (1+ν_n)^(2q)|x_n|².

Here normalized coordinates have already implemented the reality-condition weights; these extra powers specify ordinary volume-domain regularity, not a change of the source inner product. Consider the wave-energy data space E_q=ℓ²_(q+1)⊕ℓ²_q. On finite-support data the source scalar equation defines the generator graph

    A_T(x,y)=(y,−Tx/ℏ²).

Suppose a closed extension of this graph generates a strongly continuous semigroup on E_q for increasing scalar time. Every C0 semigroup on a Banach space admits some bound ||S(t)||≤M exp(ωt), M≥1. For Re s>ω the Laplace resolvent integral implies

    ||(s−A_T)w|| ≥ (Re s−ω)||w||/M

for every w in the generator domain. This necessary estimate also holds for any putative extension agreeing with finite-support data. It does not assume normality.

Choose s_N the root with positive real part of s_N²=−λ(v_N)/ℏ². Since X>0 and Y≠0,

    Re s_N = |Y|/[ℏ sqrt(2(sqrt(X²+Y²)+X))]
           ~ [B/(2√Aℏ)] v_N^(2/3),
    |s_N| ~ (2√A/ℏ)v_N.

Take w_N=(u_N,s_Nu_N), which belongs to the finite-support graph. Its norm satisfies ||w_N||_(E_q)=Θ(v_N^(q+1)) because weights are uniformly comparable to central volume on its support. The first residual component vanishes, and the second is

    (s_N−A_T)w_N = (0, (T−λ(v_N))u_N/ℏ²).

The support remains within O(L_N+1) of N, so

    ||(s_N−A_T)w_N||_(E_q)/||w_N||_(E_q)
        = O(v_N^(1/2)) = o(Re s_N).

This contradicts the necessary resolvent estimate for sufficiently large N. Hence the original second-order scalar-clock finite-support graph has **no C0 semigroup extension on any E_q**, for every real q. The same proof with the complex-conjugate carrier and the corresponding scalar-time root excludes a two-direction bounded evolution, and parity-even doubling does not change norms or estimates because the two orientation sectors decouple exactly. This is a high-volume local construction, not a choice of self-adjoint extension at infinity.

This does not assert an actual discrete complex eigenvalue, nor does it exclude highly restrictive analytic state classes, nonstandard rigging, a changed quantization or a scalar-time theory with a different physical data topology. The carrier π/2 is a quantum lattice phase, not a semiclassical small-curvature regime. It shows that the literal original finite-support constraint is dynamically more problematic than a merely unproven self-adjointness claim: even allowing nonunitary exponentially bounded evolution does not give ordinary Cauchy well-posedness on polynomial energy spaces. Singularity-state decoupling and the separate effective classical bounce remain unaffected by the logical status of this operator.

## Lean boundary

SelfDualClosedClockSemigroup.lean checks the exact frozen-symbol carrier identities, complex-root and first-order residual algebra over fields and strict sign on ordered fields. All source stencil estimates, quasimode limits and functional-analytic resolvent argument are analytical and explicitly separated from the finite kernel target.
