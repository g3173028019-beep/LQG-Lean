[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original AWE curved Bianchi II: sharp quantum signed-density upper edge and nonuniform flat limit

Primary source: Ashtekar–Wilson-Ewing, *Loop quantum cosmology of Bianchi type II models*, arXiv:0910.1278v1 (https://arxiv.org/pdf/0910.1278), Eqs.(3.16),(3.20)–(3.30),(3.33),(3.39), and the flat earlier model arXiv:0903.3397v1 (https://arxiv.org/pdf/0903.3397), Eq.(3.21). The quantum expression used here is the direct canonically normalized Hamiltonian ordering and its individual action formulas, not the preprint's inconsistent printed overall factor in the consolidated (3.39), as documented previously in awe-sharp-density-band.md. We analyze the entire signed inverse-volume-sandwiched gravitational operator in one actual quantum sector. No claim is made for a differently ordered positive density or full gravitational constraint self-adjointness.

## 1. Exact source components on the positive even lattice

Choose the positive octant and v=2,4,6,... with the singular state v=0 decoupled as in the source. At v=2 the backward curvature link to zero vanishes. The fourth term of the source changes v by ±2 without changing λ2,λ3; the first three terms shift by ±4 or 0 and translate the anisotropies by rational ratios, preserving the chosen rational orbit λ2,λ3∈Q_{>0}. Put L=λ2λ3, let

    d(v)=sqrt(v+1)−sqrt(v−1)>0 for v≥2,
    V=V_0 v, V_0=2πγ sqrt(Δ) ℓ_Pl³,
    E=πGℏ²/V_0²,
    D=(4πγ sqrt(Δ))^(1/3).

Here α>0 is the Bianchi II structure parameter; its sign only changes the orientation of the optimizing carrier. With the canonical constraint p_T²/2+Cgrav=0 from (3.16), the natural signed gravitational density form is −V⁻¹Cgrav V⁻¹. Write this as R=R_I+R_4+R_5, corresponding to the first three, the fourth, and the fifth source terms.

R_I is exactly E/16 times the dimensionless first-three-term density matrix M studied in the preceding source packet, because its actual Hamiltonian ordering is that of the Bianchi I source. On the positive v=2n lattice it splits into two volume sublattices v=2+4k and v=4+4k. On the first, the Legendre comparison gives ||M||≤24. On the second the corresponding off-diagonal coefficients a(v)=(v+2)/sqrt(v(v+4)) are smaller term-by-term than those on v=2+4k, since a(v)=sqrt(1+4/[v(v+4)]) decreases. The same diagonal bound and Legendre absolute majorant therefore give ||M||≤24 on the second as well. Consequently

    R_I ≤ (3/2)E I = ρ_crit I.

For the fourth term, the source (3.26) and (3.27) give, for positive nonzero v, the actual forward coefficient in −V⁻¹C^(4)V⁻¹ as

    +i K L^4 d(v)d(v+2)/(v(v+2)),
    K=2 α sqrt(Δ) E / D.

The backward coefficient is its adjoint, with opposite sign and the same real reciprocal-edge magnitude. The fifth term (3.30) is the multiplication

    R_5=−C X²,
    X(v,L)=L^4 d(v)^4 / v,
    C=8 α² Δ(1+γ²) E / D².

All these formulas use the specified operator inverse-triad regularization, not its large-volume approximation. The ratio of forward curvature coefficient magnitude to K X(v,L) is

    r(v)=d(v+2)/[(v+2)d(v)^3].

It obeys 0<r(v)<1 for all v≥2: rationalizing d gives d(v)=2/(sqrt(v+1)+sqrt(v−1))≥v^(-1/2) by concavity, while d(v+2)≤(v+1)^(-1/2). Thus

    r(v)≤v^(3/2)/[(v+2)sqrt(v+1)]<1,

the final inequality following after squaring from the exact positive difference (v+2)^2(v+1)−v³=5v²+8v+4. Also r(v)→1 as v→∞.

## 2. Exact upper bound and self-adjoint normalized density

Let f be finite support on the actual volume/anisotropy orbit. Pairing the forward and backward curvature terms, relabeling the backward copy, and using counting norm gives

    <f,R_4 f> ≤ 2K ∑_(v,L,shape) X(v,L)|f(v,L,shape)| |f(v+2,L,shape)|
              ≤ 2K ||Xf|| ||f||.

This uses r(v)≤1 and the fact that unilateral volume translation, with no anisotropy translation in R4, is a contraction on the positive half lattice. The curvature potential is exactly −C||Xf||². Completing the square yields

    <f,R f> ≤ (3E/2 + K²/C)||f||²,
    K²/C=E/[2(1+γ²)].

In particular the signed density bound is

    sup σ(R) ≤ ρ_crit [1+1/(3(1+γ²))],
    ρ_crit=(3/2)E=3/(8πGγ²Δℓ_Pl²).

We also obtain a genuine self-adjoint normalized operator on this sector, independent of self-adjointness of the original unbounded Hamiltonian. Let A be the self-adjoint diagonal multiplication −C X², with maximal domain D(X²) in the counting Hilbert space. The forward R4 action is K i X(v,L)r(v) f(v+2,L,shape). The ratio X(v,L)/X(v+2,L) depends only on v:

    X(v,L)/X(v+2,L)=(v+2)/v · [d(v)/d(v+2)]^4.

It is bounded uniformly over v≥2 (positive finite first sites and tends to 1). Thus the forward R4 norm is bounded by a constant times ||Xf||; the adjoint direction has the same estimate directly using the shift of Xf. Consequently R4 is relatively bounded with respect to A with arbitrarily small relative bound, by the scalar inequality x≤ε x²+(4ε)^(-1) for x≥0 and the spectral calculus. R_I is bounded symmetric. The Kato–Rellich theorem therefore gives a self-adjoint R on D(X²), with finite-support core (finite coordinate truncations are a core for the diagonal operator and relative-bound-zero perturbation preserves equivalent graph norms). The upper form inequality extends to this domain. This is a well-defined signed normalized density operator for the exact source inverse-triad ordering, not a claim that an unbounded raw Hamiltonian multiplied by v² is self-adjoint.

## 3. Sharpness in actual normalizable quantum data

We construct Weyl quasimodes approaching the stated upper edge. Let v_N=2N→∞ and consider a normalized smooth volume envelope supported in an O(√N) band about v_N with carrier exp(−iπ n/2), n=v/2. Then its shift by +2 has carrier phase −i, so the imaginary forward R4 coefficient yields a positive real contribution from each direction. Its shift by ±4 has phase −1, so the first-three-term part also saturates the positive flat density edge if the angular translations are almost invariant. The volume-envelope translation error is O(N^-1/2).

For the target curvature multiplier choose X_*=K/C>0. Define a log-product center L_N by

    L_N^4 d(v_N)^4/v_N = X_*.

Since d(v_N)~v_N^(-1/2), L_N~X_*^(1/4) v_N^(3/4). Choose regular two-log angular envelopes centered at x=y=(1/2)log L_N, with compact widths η_N=N^(-1/4). The true angular rational shifts in these rows have |log shift|=O(N^-1), so their regular translation errors are O(N^-1/η_N)=o(1) for usual smooth scaled envelopes. Apply the exact compensated fine-prime sampling construction from AWERegularAnisotropyBand to these envelopes for the finitely many actual shifts of this packet. The fine increment can be made arbitrarily smaller than η_N; the exponent box arbitrarily large so that the sampled norm tends to 1 and the additional boundary shift error tends to 0. Normalize the resulting finite-support angular state. This construction stays inside the actual Q_{>0}² orbit and also confines its true log-product to O(η_N) around log L_N, rather than just producing a nonnormalizable constant character.

On the whole support and its one-stencil enlargement, v/v_N→1 uniformly and log(L/L_N)=O(η_N+N^-1). Therefore X(v,L)→X_* and r(v)→1 uniformly there. The volume and angular approximate shift identities now give, in norm on the actual finite-support product states f_N,

    R_I f_N − (3E/2) f_N →0,
    R_4 f_N − 2K X_* f_N →0,
    R_5 f_N + C X_*² f_N →0.

For the first identity use the exact flat density coefficients: normalized off-diagonal weights a(v)→1 and diagonal relative volume weights →1; all six shifts in a row agree asymptotically with their volume carrier phases. For the fourth use the sign choice above and both shifts' constancy to leading order; the fifth is direct from uniform X. Thus the residual for R at the claimed constant upper edge tends to zero because 2K X_*−C X_*²=K²/C.

The approximate vectors belong to the actual finite-support core of the self-adjoint R, so its spectral supremum is the edge above, exactly. Unlike a mere completion of commuting effective sine variables, this proof incorporates the original noncommuting polymer translations, exact inverse-triad eigenvalue and the genuine geometry localization. It requires high volume while the curvature variable is finite and nonzero, not the low-curvature WDW regime.

## 4. Nonuniform quantum flat limit

For α>0 the sharp upper edge is independent of α because K is proportional to α and C to α². At α=0 the curvature terms vanish and the flat edge is only ρ_crit, as proved previously. Yet as α→0 the operator tends to R_I in strong resolvent sense. Indeed on every fixed finite-support test state, the exact R_4 and R_5 contributions tend to zero; all R_α are self-adjoint, and R_I bounded self-adjoint. For fixed Im z≠0 one proves resolvent convergence on the dense range of (R_I−z) applied to finite-support tests, using the resolvent bound 1/|Im z|, then extends by density. The larger upper spectral edge therefore disappears discontinuously despite strong resolvent convergence. Physically its saturating preparations move to arbitrarily large anisotropy curvature multipliers, X_*=K/C proportional to 1/α, so convergence is nonuniform in that geometry.

The positive clock-sector constraint still needs its own self-adjointness and rigging analysis; an unbounded-below normalized R does not justify transferring its saturating states through the positive projection just from ordinary norm closeness. The result is the exact signed density spectral edge for the original Hamiltonian ordering, and its nonuniform flat limit, not a claim on an arbitrary positive-frequency density ordering or complete full-volume physical evolution.

## Lean boundary

AWEBianchiIISharpDensity.lean checks exact denominator polynomial gap, scalar completion of square, source coefficient factorization and optimizing algebra. Operator relative-boundedness, compensated normalizable state preparation, norm residual and strong resolvent statements are analytic proofs, not a claim of full Lean verification.
