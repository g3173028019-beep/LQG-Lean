[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual unbounded massive-inflaton background coefficient a: synchronized high-volume/high-scalar-oscillator Airy channel and entire real essential spectrum

The original longitudinal hybrid inflaton normalized leading pair coefficient a=F_∞^+/4 is the true unique self-adjoint operator with original finite-volume×scalar Schwartz core. Its negative unbounded spectrum sufficed for the actual unstable balanced pair leading zero-channel theorem. Here determine the entire essential real spectrum of this actual background coefficient itself, not assuming its sign or treating geometry as classical. The physical massive scalar must be excited in concert with the growing true volume; a fixed smooth volume packet with fixed scalar energy does not give this regular finite-energy channel. The resulting comparison includes a genuine scalar-level transition term and exact original volume dispersion.

## 1. Exact source coefficient and synchronized reference scales

Use original positive v=4n semilattice, n≥1, V_n=V_* n, ℏ=1. Write B_n=V_n^-1(1+O(n^-2)), the actual original regulated inverse volume with its smooth large-n expansion. From arXiv:1307.5222v2 Eq.(52a), in its original ordering,

    a = m² V^(2/3)/4
        −(1/8) B^(2/3)[γ^-2 Ω0²+4πG(3πφ²+m² V² φ²)]B^(2/3).

Here m>0 is the true homogeneous scalar mass. The source Eqs.(45)-(46) yield exactly γ^-2 Ω0²=16π² G² J0 with

    (J0 f)_n=2n² f_n−α_n f_(n+1)−α_(n−1) f_(n−1),
    α_n=(n+1/2)√(n(n+1)), α_0=0.

This is the same real row used in the previous true undensitized homogeneous operator. Define positive constants fixed by the source

    c_p = m² V_*^(2/3)/4,
    c_d = (πG/2) V_*^(-1/3),
    c_g = 2π² G² V_*^(-4/3), ω=√3 m.

Let N→∞ through integer original volume labels. The physical scalar dilation for this prepared state is deliberately fixed at the central original volume N:

    (D_N f)(φ)=V_N^(1/4) f(√V_N φ), y=√V_N φ.

The true onsite scalar expression becomes V_N[3p_y²+m²(V_n/V_N)² y²]. Let e_k be the exact scalar oscillator eigenbasis of H_* =3p_y²+m² y² with eigenvalues ω(2k+1). Choose nonnegative integer k_N nearest c_p N/(2c_d ω)−1/2, so

    c_p N^(2/3) − c_d N^(-1/3) ω(2k_N+1)=O(N^-1/3).

Use fixed finite occupation offsets k=k_N+2j, j∈Z. They stay allowed for any fixed finite j set and large N and lie in one actual oscillator parity. Introduce true rescaled volume coordinate

    x=(n−N) N^(-1/3), h_N=N^(-1/3), n=N(1+N^(-2/3)x).

This balances the true geometry second difference against the varying onsite large-volume energy at order one. Using D_N throughout the packet (not D_n varying on neighbors) is important because actual occupation k_N=O(N); a small relative scalar dilation composed with that high oscillator is not negligible simply from its small parameter.

## 2. True source graph limit including oscillator transitions

First take f_j(x) smooth compact x support and finite j support, sampled as h_N^(1/2) f_j(x_n) D_N e_(k_N+2j) on original n. All tests have finite original volume support and scalar Schwartz profiles, hence are in the actual domain of a. The normalized geometry term has off-diagonal coefficients

    +c_g α_n n^(-2/3)(n+1)^(-2/3) [1+O(n^-2)]

and adjacent lower counterpart, with diagonal −2 c_g n^(2/3)[1+O(n^-2)]. The off-diagonals are c_g n^(2/3)[1±(1/3)n^-1+O(n^-2)]. Thus the constant and first-derivative residuals vanish in scaling x at fixed compact support, and the true symmetric second difference tends to c_g ∂_x². A Taylor expansion to second order gives error bounded by C_f n^(2/3)h_N³ plus C_f(n^(-1/3)+N^(-2/3)), all tending to zero uniformly on the chosen compact x support, even without higher-order cancellation. The finite oscillator offsets do not enter the geometry coefficient because of the fixed D_N.

For the positive onsite mass term one has

    c_p n^(2/3)=c_p N^(2/3)+(2/3)c_p x+O_f(N^-2/3).

The actual scalar term in fixed y is exactly

    −c_d N^-1/3 (1+ε_N x)^−4/3[H_*+
       (2ε_N x+ε_N² x²) m² y²] ·[1+O(n^-2)],
    ε_N=N^-2/3.

The leading H_* energy cancels the positive mass term by the choice of k_N; its finite j offsets vanish in this scaling. The first variation of the inverse-volume coefficient contributes +(4/3)c_p x times the identity. The varying scalar quadratic term, however, is not diagonal: write m² y²=(ω/2)(b²+b†²+2N_b+1). On high occupation k_N+2j its normalized action converges to

    (m² y²)/N → (c_p/(4c_d)) [L+L*+2I]

on finite j support, where L shifts j by one. This is direct from the true ladder coefficients √[k(k−1)]/N→k_N/N and similarly upward; all offsets differ from k_N by O(1). Thus the varying scalar potential contributes −(c_p/2)x(L+L*+2I). Combining with the preceding mass and coefficient variation gives the exact leading onsite comparison c_p x[I−(L+L*)/2]. Higher terms vanish in norm, since H_*,m² y² on this finite level window have norms O(N) while their neglected scalar coefficients after the expansion are O(N^-1/3 ε_N²)=O(N^-5/3), and finite-offset leading errors are O(N^-1/3).

After the unitary Fourier transform of the offset j variable to angle θ, the resulting genuine comparison is

    A_ref = c_g ∂_x² + λ(θ) x,
    λ(θ)=c_p(1−cos θ)≥0.

The internal phase θ describes the high oscillator occupation transitions ±2, not a new angular geometry coordinate. The λ term would be missed if one evaluated the high scalar diagonal energy at N, or neglected actual variation of its mass term. There is no continuum replacement outside the explicitly scaled packet.

For a precise contraction I_N on the reference Hilbert L²(dx;ell²(Z)), use h_N cell averages around x_n instead of point samples and map j to actual e_(k_N+2j), dropping only indices not yet nonnegative at each finite N. These cells and target oscillator vectors are orthogonal, so I_N is a contraction; norm tends to reference norm by density, since finite j and compact x are eventually covered. For smooth compact tests cell averages are h_N^(1/2) times point values plus smooth O(h_N²) profiles with bounded derivatives. The source geometry difference acting on these corrections stays O(h_N²), by the same second-difference cancellation; the huge onsite mass/scalar terms on each finite j cancel to bounded comparison coefficients before applying the profile correction, so its onsite remainder is likewise o(1). Thus actual graph convergence holds:

    ||a I_N f−I_N A_ref f|| →0,
    ||I_N f||→||f||,  I_N f ⇀0

on every finite-j smooth compact-x reference core vector. Point norms of uniformly small residuals sum correctly because the n-cell weights are h_N over a bounded x length. All actual I_N f are source-domain finite supports/Schwartz, with no implicit change in the operator.

## 3. Reference spectral theorem, actual essential spectrum, and regular prepared spectral values

Fourier transform x to p. For each θ≠0 mod 2π, λ(θ)>0 and the reference operator is

    A_ref(θ)=i λ(θ) ∂_p−c_g p² .

Multiplication by G_θ(p)=exp(−i c_g p³/[3 λ(θ)]) gives the exact gauge identity A_ref(θ) G_θ f=G_θ iλ(θ)∂_p f. Thus it is self-adjoint and unitarily equivalent to the ordinary translation generator, purely AC with spectrum R. The zero λ set has Haar measure zero, so the complete direct-integral reference spectrum is purely AC R. At that exceptional reference θ one may take the ordinary free Laplacian fibre without affecting the direct integral.

The reference finite-j smooth compact-x test space is a graph core. In exact gauge reference representation first localize θ to compact sets away from λ=0 and p to compact smooth functions, giving a core for the direct integral first derivative (by its spectral/Sobolev core). Undo the smooth phase on those supports; inverse Fourier p yields Schwartz x with smooth angular dependence. Cut off x smoothly in ∂_x² and x-weight graph norms, then approximate θ by finite trigonometric polynomials using bounded λ. This gives graph density of the stated sampled core. Thus actual source graph convergence and universal nonreal resolvent bounds imply genuine comparison

    ||(a−z)^−1 I_N f−I_N (A_ref−z)^−1 f||→0

for all reference vectors and nonreal z. Every reference approximate eigenvector at any real ξ gives, by choosing N sufficiently large after each fixed core approximation, normalized actual weakly escaping source Weyl vectors. Hence

    σ_ess(a)=R.

In particular both its stable-small-|ξ| intervals and inverted-oscillator regions are actually populated by the original massive background operator; no assumption about such support is needed. This statement is about its essential spectrum set, not by itself about fixed-vector AC spectral densities.

The reference also has regular spectral density at every chosen real ξ0. On Fourier p and compact θ support away λ=0 choose probe G_θ(p)η(p)F(θ), with smooth η and F. Fourier transform p to conjugate k, energy E=−λ(θ) k. Exact finite reference pairing density at ξ0 is

    ρ_(f,g)(ξ0)=∫ dθ [conj(F(θ)) H(θ)
       conj(η̂(−ξ0/λ)) ζ̂(−ξ0/λ)] / λ(θ)

with normalized angular Haar measure and unitary p Fourier convention. Suitable probes give nonzero regular positive density (at ξ0=0 choose η̂(0)≠0). Genuine earlier resolvent graph convergence transfers these to ordinary raw normalized spectral-window densities in the ordered actual preparation limit: fixed width first N→∞, then width→0, or a suitably selected diagonal N sequence. This is a physical spectral preparation of original coefficient a with jointly high volume and high massive scalar occupation, not fixed normalizable original background's spectral measure.

## Scope

The whole essential real spectrum of the actual uncompressed massive background a appearing in original normalized leading UV-renormalized source, and a true synchronized two-scale regular spectral preparation mechanism are established. The scalar transitions generated by actual changing volume mass term are retained instead of postulating one frozen scalar occupation. The full original interacting constraints need not reduce to this coefficient; fixed-source ordinary zero density of a itself, whole noncommuting renormalized constraint, and exact unbounded densitization closure remain distinct open problems. Lean checks finite oscillator offset, scalar coefficient cancellation, mesh and Airy gauge arithmetic. Actual high-occupation ladder limits, source graph comparison, reference self-adjointness and real essential spectrum are analytical.
