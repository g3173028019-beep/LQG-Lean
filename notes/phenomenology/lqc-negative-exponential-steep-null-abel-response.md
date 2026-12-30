[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An actual global scalar-null packet detects the zero surface in one real extension and not the other

For the full orientation-even negative-exponential constraint of [Ashtekar–Singh (2.45),(4.22)](https://arxiv.org/pdf/1108.0893) and [Cailleteau et al. (3)](https://arxiv.org/pdf/0808.0190), let c=√(12πG) and a=λ_s√(8πG)/2. Under the **steepness condition a>c, equivalently λ_s>√6**, construct two fixed real self-adjoint realizations and countably many actual compact-scalar-slab sources k_j for which the matched positive Abel group average tends to zero but the other has strictly positive lower limit. This excludes a difference that is merely two different rates of convergence to zero. It is deliberately not asserted for the paper's illustrated λ_s=1; the [different-rate result](lqc-positive-abel-same-source-contrast.md) does cover that value. Nor do we assert existence of a finite limit for the unmatched density.

## Building true past scalar-null waves is an evolution problem, not an auxiliary free approximation

In scalar time t=φ the exact zero equation is u''+[Θ+q exp(2at)N²]u=0, Θ=−c² D_lat, where N multiplies by n≥1. Set x=log n, y=x+c t; the past ray y bounded lies at arbitrarily large true lattice volumes. Write α=2c, β=2(a−c)>0. Given any bounded open y-interval I, there exists a finite-codimensional real linear subspace of compact smooth profiles F∈C_c^∞(I) with a genuine homogeneous solution U_F for which, as t→−∞,

    ||U_F(t)−F(log n+c t)||_K →0,
    ||U_F'(t)−c F'(log n+c t)||_K →0,       K=ℓ²(1/n).          (1)

In particular both true scalar past norms are bounded. This is stronger than finding packets whose auxiliary constraint value goes to zero or using an e^(isA) group wave operator.

Here is a construction which works even arbitrarily close to a=c on its steep side. Fix K₀>a. For a smooth translated profile G, Taylor expansion of the actual symmetric shifted-volume stencil gives to any finite order

    D_lat G(x) = ∂x²G(x)+Σ_{j≥1}e^(−2jx) P_j(∂x)G(x)+remainder,
    P_j(z)=2 [ binom(z,2j+2)+(1/2)binom(z,2j+1) ].

Indeed the two shift operators are (1±h)^∂x evaluated at h=1/n, with weights 1±h/2 and common prefactor h^−2; odd powers cancel. For example P₁(z)=z(z−1)²(z−2)/12. For profiles supported in I and t sufficiently negative the sampled remainder after j=J is O(e^(2(J+1)c t)) in K, including the few shifted points at support edges, by uniform Taylor estimates with finitely many derivatives. The logarithmic interval has bounded total mesh weight and is far from n=1; sampling norm converges to the dx norm.

Consider the finite rates 0≤r<K₀ in {jα+lβ: integers j,l≥0}, counting coincidences only once. Seek a comparison packet Σ_r e^(rt)F_r(y), F₀=F. Equating rates in the *original* equation yields, for positive r,

    2c r F_r'+r²F_r
       = c² Σ_{j≥1} e^(−2jy) P_j(∂y)F_{r−jα} − q e^(2y)F_{r−β}
       =: Y_r,

where absent rates mean zero. If the previous profiles are compact in I, the right side is compact there. The solution started at zero to the left of the support is

    F_r(y)=(2cr)^−1 exp(−r y/(2c)) ∫_{−∞}^y exp(r z/(2c))Y_r(z) dz.

It is compact in the same interval after imposing just one real homogeneous moment ∫exp(r z/(2c))Y_r(z) dz=0. Restrict the initial F successively to the kernel of each such functional; previous profiles depend linearly on F. Finitely many rates impose at most finitely many conditions on the infinite-dimensional C_c^∞(I). Degeneracies of the rates combine in Y_r and do not require division by a vanishing r. This compact-profile construction avoids hiding a growing right tail in the exponentially large physical potential.

Taking enough true Taylor coefficients leaves full-equation source norm O(e^(K₀t)) in K; both discarded potential and lattice terms have rate ≥K₀ on the bounded profiles, while the physical volume support is allowed to diverge. On any finite scalar interval the true coupled Cauchy propagator exists in the strong instantaneous energy norm, with forward bound exp(a(t−s)) for t≥s: the energy derivative is 〈U,H'U〉/2 with 0≤H'≤2aH. For an inhomogeneous source the forcing cost is its K norm. Evolve the comparison data exactly starting at s and send s→−∞. The difference correction up to t has strong energy norm bounded by

    C ∫_{−∞}^t exp(a(t−s)) exp(K₀s) ds = O(e^(K₀t)).

This also makes the approximants Cauchy at every finite t, so an exact solution is obtained. The [logarithmic gap estimate](lqc-negative-exponential-no-zero-point-spectrum.md) turns its energy-position remainder into a K-norm O((1+|t|)e^(K₀t)) at the past end. All positive-rate comparison terms go to zero as do their scalar derivatives. This proves (1). The solution has finite instantaneous energy at a finite time, hence true finite-energy right endpoint scattering and auxiliary L² norm on the right half-line by [the exact coupled right-end proof](lqc-full-exponential-right-endpoint-scattering.md).

## Fixed admissible realizations with a positive lower zero-shell response

For two such real profiles the exact Wronskian computed at the past end by (1) is

    W(U_F,U_G)=c ∫(F G'−F'G)dy=2c∫F G' dy.                   (2)

Within each interval there are two compatible profiles with this pairing nonzero. On C_c^∞(I) the map from F to that skew functional of all G is injective (else F'=0). A finite-codimensional subspace cannot be totally isotropic: its image would be inside its finite-dimensional annihilator. Normalize one such pair on each of countably many disjoint bounded intervals. Equations (1)–(2) give W(U_i,V_j)=δ_ij and zero pairings among the U's and among the V's. These are different actual zero waves, not independent volume cutoffs.

For the fixed scalar cutoff ζ selecting the right end put f_i=ζU_i, g_i=ζV_i, h_i=S*f_i, k_i=S*g_i. Each source lies in one finite scalar slab by the exact equation. The domains obtained by adjoining all the f_i, respectively all the g_i, are symmetric by Wronskians, conjugation invariant and densely defined. Each embeds in a real self-adjoint realization A_f, respectively A_g. No preferred extension is assumed. At the matched g-domain any finite-source combination k=Σb_i k_i has positive Abel readout

    D_g(ε;k)=〈k,(ε/π)(A_g²+ε²)^−1k〉=(ε/π)(||Σ b_i g_i||²+o(1))→0.

At A_f use F_T formed by cutting Σb_i U_i from zero to one on [−2T,−T] in the past, still leaving its true right tail unchanged. The resulting test lies in Dom A_f; compact-scalar cutoff changes are minimal-domain changes by strong Cauchy density and the original finite-volume core. Its exact overlap with k has magnitude Σ|b_i|² by (2) and the cutoff Wronskian primitive. Because **both** past norms in (1) are bounded,

    ||A_f F_T||²≤(C_J/T)Σ|b_i|²,          ||F_T||²≤C_J T Σ|b_i|².

Here J is the fixed finite subset of intervals, and constants are uniform on its coefficients. Resolvent duality, with T=ε^−1, proves for every sufficiently small ε

    D_f(ε;k) ≥ c_J Σ|b_i|².                                  (3)

Thus on these fixed preparations a positive lower zero-energy Abel response in one admissible realization contrasts with an actual zero limit in the other. Interchanging f and g does the same for h. It does not follow that the unmatched limit always exists or is finite, or that (3) supplies a full rigging map on an arbitrary dense test space. It does show an experimentally interpretable mathematical distinction using a nonnegative frequency filter on the original constraint, not just a real off-shell amplitude, in this specified steep family.

Finite Lean companion: `LQG.Phenomenology.LQCExponentialNullPacketZeroResponse` verifies the leading and first nonzero original-stencil symbols, the characteristic transport/weighted derivative, shifted exponential rates, integrated symplectic primitive and bounded-wave Abel cutoff scale. The strong propagator limit and spectral inequality are proved analytically above.
