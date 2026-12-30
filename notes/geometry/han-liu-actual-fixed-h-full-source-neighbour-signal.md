[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine fixed-h finite-time neighboring scalar signal under the full original signed source

The actual scalar endpoint algebra and finite-source coefficient tomography now permit a direct local dynamical calculation at fixed nonzero Planck parameter, with the full original Han–Liu signed gravity plus independent scalar source and not its linearized tangent Hamiltonian. For two distinct graph vertices, the scalar configuration commutator has vanishing time coefficients through second order. On genuine real product scalar preparations of arbitrary spatial configuration centers and zero momentum centers, the third coefficient of the FULL actual evolution is exactly the symmetrized product of the two actual inverse-volume words with the actual scalar stiffness entry. This remains true with the genuine noncommuting gravity words and the full gravity Hamiltonian, because their other possible terms vanish or combine using the real scalar preparation's exact canonical covariances. It supplies a genuine neighboring nonzero signal using bounded scalar Weyl observables at finite proper time at any fixed ℏ>0.

## 1. The actual source and exact derivative algebra

Use [Han–Liu 2101.07659v1](https://arxiv.org/pdf/2101.07659v1), Eqs.(2.30)–(2.34),(2.55)–(2.68), in the same sign/proper-time convention as the preceding true material response. In conventional notation change the sign of the real scalar p if necessary to write [q_x,p_y]=iℏ δ_xy and use the forward U(t)=exp(−itH/ℏ) with the signed C orientation. Here q_x denotes the independent scalar field coordinate at a true graph vertex (not the spatial metric), and p_x its canonical momentum. The actual massless source is
    H=H_GR + (1/2) sum_v D_v p_v² + (1/2) sum_ab B_ab q_a q_b.
All D_v and B_ab are exact gravity words defined by the original source in the preceding fixed-h tomography, with B_ab a symmetric spatial Hessian. Write B_ab=sum_v B_ab^(v) by its actual gradient center. The previous exact endpoint proof gives
    [D_x,D_y]=0 (x≠y),  [B_ab^(v),D_x]=0 (v≠x).
All of these are statements on the real finite Peter–Weyl times Schwartz physical core preserved by the finite words. No separate positivity of the inverse-volume operators or the signed full H is required. The full stipulated original self-adjoint H is used in the finite-time experiment below.

Let δO=(i/ℏ)[H,O] as a genuine core derivation. Its action on the scalar coordinates follows exactly from the actual quadratic source:
    δq_x=D_x p_x,   δp_x=−sum_z B_xz q_z.
For any gravity coefficient A, its core commutator with a scalar coordinate is zero. Crucially, by the exact opposite-endpoint result,
    δD_x=L_x+(1/2) sum_ab K^x_ab q_a q_b,
    L_x=(i/ℏ)[H_GR,D_x],  K^x_ab=(i/ℏ)[B_ab^(x),D_x].
The kinetic terms at all vertices commute D_x, including the x term itself. Among gradient terms only those at center x may fail to commute D_x. Thus δD_x has no scalar momentum factor, and [δD_x,q_y]=0 for ALL y. No conclusion that L_x vanishes is used.

For x≠y, [q_x,q_y]=[δq_x,q_y]=[δ²q_x,q_y]=0, since
    δ²q_x=(δD_x)p_x+D_x δp_x.
This is an exact operator statement on the core. Differentiating once more,
    δ³q_x=(δ²D_x)p_x+2(δD_x)(δp_x)+D_x δ²p_x.
The middle term commutes q_y. Differentiating the identity [δD_x,q_y]=0 using the actual derivation, at x≠y,
    [δ²D_x,q_y]=−[δD_x,D_y p_y]
                =−[L_x,D_y]p_y−iℏ D_y sum_z K^x_yz q_z.
Indeed [K^x_yz,D_y]=0 for x≠y by exact center localization. Likewise [B_xz,q_y]=0 gives [δB_xz,q_y]=−[B_xz,D_y]p_y. The actual differentiated momentum equation therefore gives
    [δ²p_x,q_y]=sum_z [B_xz,D_y] p_y q_z + iℏ B_xy D_y .
Keeping all orders, the exact third normalized commutator on the core is
    [δ³q_x,q_y]/(iℏ)
       = −([L_x,D_y]/(iℏ)) p_y p_x
         − D_y sum_z K^x_yz q_z p_x
         + (D_x/(iℏ)) sum_z [B_xz,D_y] p_y q_z
         + D_x B_xy D_y.                                      (1)
This expression retains the full actual H_GR term L_x and all true noncommuting local inverse-volume/gradient corrections. The normalized coefficient would not generally be the scalar frozen-gravity value on an arbitrary entangled physical state.

## 2. Exact third coefficient on a genuinely inhomogeneous scalar center

Take an arbitrary normalized gauge-invariant finite-spin gravitational vector χ, and on the actual scalar factors a product of real normalized smooth Gaussian wavefunctions with arbitrary real configuration centers f_v (e.g. any sample of the previously studied genuinely nonuniform scalar profile), zero momentum centers and arbitrary finite positive widths. Let ψ be this actual vector. Gaussianity is more than needed; its exact real product covariances give, for x≠y,
    <p_y p_x>=0,    <q_z p_x>=(iℏ/2) δ_zx,
    <p_y q_z>=−(iℏ/2) δ_yz.
The diagonal covariance follows by integration by parts in a normalized real Schwartz wavefunction; translating its center leaves it unchanged. Distinct-site correlations factor with zero momentum centers. Hence the potentially genuinely gravitational L_x term in (1) vanishes precisely in this preparation, not by replacing H_GR. The remaining expectation is
    <D_x B_xy D_y +(1/2)D_y[B_xy^(x),D_x]−(1/2)D_x[B_xy,D_y]>_χ.
Because only the actual x-center word can fail to commute D_x and D_y commutes that center, the positive correction is exactly (1/2)[B_xy,D_x]D_y. Expanding both commutators, all middle ordered D_x B_xy D_y terms cancel, leaving
    <ψ,[δ³q_x,q_y]ψ>/(iℏ)
        = <χ, (B_xy D_x D_y + D_x D_y B_xy)/2 χ>.               (2)
The two inverse volume words commute with one another across distinct vertices, but neither was assumed to commute with the true edge stiffness word. This is precisely the symmetric product of those actual operator matrices. It is a real coefficient on the original physical domain and remains independent of arbitrarily nonuniform real scalar configuration centers in the stated preparation. In particular the full actual first nonzero candidate separated scalar response has the true local graph Hessian support: along an axial distance-two pair the B_xy entry itself cancels in the original sign-average, while the neighboring true axial link has B_xy=−(G_x^{ii}+G_y^{ii})/2.

## 3. Existence at every fixed nonzero Planck parameter, not a Planck-first limit signal

For an axial link x,y choose the positive regular homogeneous orthogonal graph geometry in the original source at any fixed graph, with nonzero physical scale a. The actual original regular principal symbols proved previously give D_x=D_y=(μ³a³)^−1 and B_xy=−μ a exactly at that homogeneous principal reference. Hence the symmetric product in (2) has regular nonzero principal symbol
    −1/(μ^5 a^5).
The established local finite-word semiclassical principal calculus for these particular holonomy/volume/flux words on actual regular Gauss packets then gives a nonzero expectation of that symmetric word for some sufficiently small ℏ. By the exact spin preservation of all these scalar coefficients, one can pick a normalized finite single spin-component gravity vector of such a packet with nonzero expectation: the signed semiclassical expectation is a diagonal sum over spin blocks. The sum converges for the heat-kernel Gaussian spin tails and the finite polynomial-growth source words. Equivalently one can truncate by finite Peter–Weyl spin projection to a nonzero finite-component expectation, since these projections commute the exact coefficient words. No conclusion about the full time propagation of that projected state is needed to obtain the nonzero core matrix element.

The nonzero result transfers to EVERY fixed ℏ>0 without taking a classical time-evolution limit. The original quantization before any semiclassical approximation has p_hat=(iℓ_P²/(2a_f²))R and ℓ_P²=ℏκ (from Eq.(2.30) and its definition), with gravity Hilbert and the dimensionless group derivative matrices independent of ℓ_P. By Eq.(2.60)–(2.61) V_v is exactly ℓ_P³ times a dimensionless word (with other constants fixed). Each Q_{1/3}(e) therefore scales exactly as ℓ_P; the inverse-volume word (2.65), with three such Q factors and ℓ_P^-6, gives D_v=ℓ_P^-3 times an ℓ_P-independent operator. The flux differences X_i are proportional to ℓ_P², so the true G_v^{ij}, and every B_xy, are ℓ_P times ℓ_P-independent operators. The symmetric product (2) thus equals ℓ_P^-5 times one fixed dimensionless Hermitian word, exactly for all nonzero ℓ_P, including its orientation and noncommuting factors. Its nonzero finite spin-block vector just found is a vector of the SAME dimensionless Hilbert at every ℏ, with the nonzero expectation simply rescaled. Hence for any fixed nonzero Planck parameter there is an actual normalized gauge-invariant finite-spin χ giving a nonzero coefficient (2). This does not assert the same fixed spin vector is a sharply peaked geometry of a specified physical size at arbitrary ℏ; the statement is existence of a true fixed-ℏ separated quantum signal. The actual scalar product Gaussian configuration centers may still be chosen arbitrarily nonuniform.

## 4. Actual bounded Weyl probes and a finite real proper-time signal

The unbounded q coefficient calculation on the core is now converted to a bona fide bounded two-time commutator under the FULL original U(t), without claiming that evolving vectors remain in the core. Let A(α)=exp(iα q_x), B(β)=exp(iβ q_y) be the original scalar phase Weyl operators for fixed real parameters at the two distinct vertices, both bounded unitary and preserving the finite-spin times Schwartz core.

For a fixed α all first derivatives δA act on gravity D_x and scalar q_x,p_x only, since the kinetic term at x is the only noncommuting part of the full source with A. Thus [δA,B]=0. At second order, differentiating δA introduces δD_x, which contains no scalar momenta anywhere, and δp_x, which is a gravity coefficient times scalar configurations only. Any remaining p factors are at x. Hence [δ²A,B]=0 for x≠y. The order-zero commutator also vanishes. These statements are exact on the core for arbitrary finite Weyl parameters.

The third coefficient f_3(α,β)=<ψ,[δ³ A(α),B(β)]ψ> is a smooth function of both real parameters near zero: all finite polynomial source words, products and scalar phase pulses act smoothly in Schwartz seminorms on these actual finite-spin vectors. Its mixed derivative at parameter zero is
    ∂α∂β f_3(0,0)=−<ψ,[δ³q_x,q_y]ψ>,
nonzero for the χ just constructed by (2). Consequently there exist fixed arbitrarily small finite nonzero α,β for which f_3 itself is nonzero. No exchange of an unbounded field limit with the full time evolution is required for this conclusion.

For those fixed bounded A,B set
    F(t)=<ψ,[U(t)^* A U(t),B]ψ>
         = <U(t)ψ,A U(t)Bψ>−<U(t) B†ψ,A U(t)ψ>.
The vectors ψ,Bψ,B†ψ are in the common invariant algebraic core and hence in Dom(H^k) for every finite k; the chosen actual full H extends and agrees with the core operator. The spectral theorem makes their U(t) vectors C^4 as Hilbert vectors, with derivatives (−iH/ℏ)^k U(t)ψ and corresponding bounded vector norms on compact real time intervals. The displayed bounded-A inner products thus are C^4 without applying an unbounded word to an unknown out-of-core evolved state. Their derivatives at zero are exactly the core commutator expressions just derived by differentiation, including all full gravity contributions. Taylor's formula gives
    F(t)=(t³/6) f_3(α,β)+O(t⁴)
at that fixed graph, state, finite α,β and fixed ℏ. The remainder bound follows by products of the finitely many H^k norms of ψ and its bounded Weyl translates, for k≤4; no assertion of an analytic full-H orbit or a state-independent bound is made. Since f_3≠0, F(t) is nonzero for all sufficiently small positive REAL material proper durations. This is a genuine bounded two-time separated-neighbor quantum commutator in the actual source physical Hilbert and full unitary. It does not merely compare scalar stress energies or evolve a scalar-only frozen geometry.

The result also identifies the zero second derivative and the first nonzero local stiffness coefficient on the original finite graph, but it is not a Lieb–Robinson theorem or a relativistic fixed-ℏ continuum limit. The short time at which the actual signal is verified can depend on the graph, ℏ, state and parameters. The earlier actual resolved smooth continuum causal response remains its own ordered approximation. Establishing quantitative uniform quantum spatial propagation beyond this exact local finite-time signal requires additional true full-source estimates.

**Verification.** HanLiuActualFixedHNeighbourSignal.lean checks the genuinely noncommuting center-local correction, exact symmetric coefficient combination (as linear vector endomorphisms), regular nonzero neighboring coefficient and dimensionful nonzero scale. The actual canonical derivation and covariance contraction, nonzero spin-block argument, smooth Weyl coefficient derivative and full-H Hilbert-vector Taylor proof are rigorous analytic steps above.
