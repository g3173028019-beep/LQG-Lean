[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The steep fixed-domain ordinary rigging has a genuine matched zero-wave representative

The [fixed-domain steep original bare rigging](lqc-steep-fixed-domain-ordinary-null-rigging.md), a>c, gives the explicit positive ordinary two-sided zero-density Gram γ(H,G)=(4c/π)∫₀∞ k overline(Ĥ) Ĝ dk on genuine compact-clock auxiliary sources k_G formed from odd compact null profiles. A further actual dynamical result identifies its wavefunctional on a dense class of those source preparations. The physical wave is the genuine weak even-null matched solution with profile (Hilbert transform of G)/π, not the compact odd input itself. To give that interpretation a mathematically allowed original scalar wave, we extend the true compact-profile wave map in a weighted decay class by the original inverse-energy propagation and then approximate it by true strict matched even states. No unbounded free transform is assumed to preserve an unspecified self-adjoint graph.

## Weak null solution map for decaying noncompact profiles

Retain the exact original unscaled homogeneous scalar equation in the actual K=ℓ²(1/n),

    u''+H(t)u=0, H(t)=Θ+q exp(2at)N²,     t=φ.

The previously proved [weak inverse energy identity](lqc-negative-exponential-no-zero-point-spectrum.md) holds on its genuine weak solutions: with R(t)=H(t)⁻¹, J(t)=||u||²+<u',R(t)u'>, one has J'=<u',R'u'>≤0. It also gives for an inhomogeneous scalar source g on a finite interval,

    sqrt(J(t)) ≤ sqrt(J(s)) + ∫_s^t ||R(τ)^{1/2} g(τ)|| dτ
              ≤ sqrt(J(s)) + C∫_s^t (1+|τ|)||g(τ)|| dτ   (s≤t<0).

Indeed the extra derivative term is 2Re<u',Rg>, and the true moving instantaneous gap bound gives ||R||≤C(1+|t|)². Derive first on smooth data and extend by the earlier weak energy approximation. The critical point is the forward **weak** estimate has no exponential past-time growth factor. We do not claim the analogous bound for the stronger instantaneous energy.

Let y=log n+ct and δ<min(c,a−c). Choose weighted Sobolev profiles F with finite norm

    ||F||_{m,M}² = Σ_{j≤m} ∫ (1+y²)^M |∂_y^j F|² dy,

where m≥6 is fixed and integer M≥3. In the scalar past T=−t take the smooth comparison on the actual lattice

    F_app(t,n)=χ(y/T)F(y),

with χ=1 for |y|≤δ/2 and zero for |y|≥δ. For every such F the cutoff comparison is strict at each finite clock and has compact volume support. On its entire support log n≥(c−δ)T and q exp(2at)n²=q exp(2(a−c)t+2y) is exponentially small. The genuine logarithmic stencil estimate gives exponentially small ∂_y² substitution error there, with source norm controlled by the y-H⁵ derivatives. All other leading residual terms come from the exact free null derivative cancellation: the clock derivative at fixed n is c∂_y−∂_T; the squared clock derivative minus c²∂_y² is ∂_T²−2c∂_T∂_y. Acting on the comparison produces only derivatives of χ or its derivatives multiplying F,F', supported at |y| comparable to T. Their K norm is bounded by C T^(−M−1)||F||_{m,M} using the weighted norm and the uniform shifted log-mesh sampling estimate (cell lengths ≤log 2, 1/n comparable, apply one y derivative for quadrature). Including the true potential and stencil gives the full genuine source bound

    ||C F_app||_K ≤ C ||F||_{m,M}
                    [T^−M−1+exp(−γT)].

The same cutoff tails give ||F_app−F(y)||_K≤C T^−M and ||∂t F_app−cF'(y)||_K≤C T^−M. All estimates use original n and its weight, not an unregulated free log coordinate state.

Starting true weak evolution at successively earlier times with comparison Cauchy data, the above inverse-energy bound shows these exact solutions are Cauchy in the weak space K⊕K_{−1} at every fixed finite later clock: the integrated difference forcing is bounded by C||F||_{m,M} T^{1−M}, tending to zero. The limit U_F is the actual weak original homogeneous solution, with

    sqrt(J_t(U_F−F_app)) ≤ C ||F||_{m,M} T^{1−M}

for t=−T sufficiently early. The map F↦U_F is continuous from the indicated weighted profile norm into local weak Cauchy norms and hence local L²(dt;K). Reversible true weak propagation extends it through any finite scalar time, and genuine weak right scattering gives normalizable right scalar tails and weak true temporal traces. We make no blanket assertion of strict right trace regularity for decaying noncompact input F.

For a compact admissible profile this construction agrees with the earlier **strict** true null wave, not a different weak continuation: their comparison residuals and known exponential strong remainder make the difference's J tend to zero as t→−∞ (||R|| grows only quadratically), so monotonicity of the nonnegative homogeneous J forces that difference zero at every finite clock. The same argument gives uniqueness within the specified inverse-energy asymptotic class for general weighted F.

## Approximation of the Hilbert-transform profile by actual matched even waves

The finite admissibility conditions were shown previously to be exponential-polynomial moments of the initial compact F. For a real parity subspace and the weighted H^m_M norm, the closure of the compact admissible subspace consists of the vectors annihilating those finite linear combinations of moment functionals that extend continuously to the weighted space. Indeed the annihilator of the finite common kernel in compact tests is their algebraic linear span; restricting to bounded functionals and applying Hahn–Banach proves the assertion because compact tests are dense in the weighted space. Under even parity no nonzero exponential term can give such a continuous functional: translate a fixed bump and its parity mirror, whose weighted norms grow only polynomially, while a nonzero maximal real exponential component grows exponentially at one end. Thus every bounded combination is some polynomial moment of bounded degree from that finite span. We do not need to classify precisely which polynomial degrees are continuous for that M.

Take a compact real odd admissible G, imposing additionally all ordinary polynomial moments up to a sufficiently large fixed integer N. The resulting probe space remains dense in the odd H¹ (and thus in the earlier homogeneous half-derivative physical completion): adding finitely many polynomial moment constraints leaves no nonzero H¹-bounded annihilator by the same translated-bump or broad-bump argument. Let ℋ denote the ordinary Hilbert transform on y, Fourier multiplier −i sign(k), and set

    F_G=(1/π) ℋ G.

It is real even. The compact G and its vanishing moments make ℋG and its fixed derivatives decay polynomially of arbitrarily high chosen order: expand 1/(y−s) in powers of s/y outside twice the support radius, with all first N moments zero. More precisely the remainder is O(|y|^(−N−2)) and fixed derivatives decay correspondingly. Its Fourier transform is differentiable through all those zero derivatives at k=0 since Ĝ vanishes to order N+1 there and the multiplier only changes sign. Thus all moments of F_G through degree N that exist are zero; with the displayed decay they exist through degree N. Choose N above m,M and all polynomial degrees appearing in the finite admissibility span. Then F_G belongs to the above weighted H^m_M and annihilates all its bounded moment combinations. It can therefore be approximated in precisely that weighted norm by real even **compact admissible profiles** F_j.

Each U_{F_j} is the earlier true strict matched wave defining the chosen even-null reference domain, and the weighted continuity proves U_{F_j}→U_{F_G} in local physical K and weak Cauchy scale, also in its genuine weak future trace. This supplies the actual matched generalized representative U_{F_G} in the closure of that intended physical sector. It does not assume arbitrary weak traces satisfy a pointwise strict graph boundary law. Reality, nonzero Hilbert transform of a nonzero odd profile, and the defining past asymptotic give a nonzero physical wave. It cannot vanish on any entire open scalar interval by the actual Cauchy uniqueness.

## Exact Green wavefunctional equals the raw physical Gram

For every compact odd admissible probe H, k_H=C*(ζ U_H), the previous true mixed Green pairing with any admissible compact even F is

    <k_H,U_F> = 2c ∫ overline(H(y)) F'(y) dy.

This is an actual finite scalar interval pairing with the exact cutoff source, not an inner product of two nonnormalizable full histories. It extends to F=F_G by the proved local original K convergence and weighted profile convergence. Now the Fourier convention gives i k F̂_G(k)=|k| Ĝ(k)/π. Odd parity of both H and G makes the negative k integral equal its positive counterpart. Hence

    <k_H,U_{F_G}>
      = (2c/π)∫ℝ |k| conjugate(Ĥ(k)) Ĝ(k) dk
      = (4c/π)∫₀∞ k conjugate(Ĥ(k)) Ĝ(k) dk
      = η_bare(k_H,k_G).

The final equality is the independently established ordinary fixed-domain zero group-average Gram. Thus on this actual source algebra the rigging functional has the explicit original coupled matched wave U_{F_G}, with the correct absolute normalization. Its vanishing on compact minimum-core constraint tests also follows directly from the distributional original weak equation. This connects the raw compact-source rigging with real scalar dynamics and its positive exact geometric clock/volume conditional measures on every finite interval for a dense physical profile class. It is not just an abstract free null-wave label. The local weak construction necessarily allows an even noncompact profile: using the compact odd G itself as the matched wave would violate the actual boundary graph and produce the wrong flux pairing.

The true raw Gram and this true matched-wave representative are now compatible through a fixed physical Hilbert transform, without energy-dependent normalization or phase randomization. We do not assert that all approximate spectral packets converge locally to this representative for arbitrary compact sources, nor that every completed homogeneous half-derivative profile has a strict local graph representative. The critical a=c case, where the potential term on a null ray is not exponentially small, is excluded.

Lean 4.37.1 LQCExponentialSteepNullPhysicalWavefunctional.lean checks the exact weak forced inverse-energy numerator, Hilbert-transform/derivative sign multiplier, genuine two-sign folded flux normalization and uniqueness from arbitrarily small past energy. Weighted approximation, true weak Cauchy construction and actual Green wavefunctional are analytic.
