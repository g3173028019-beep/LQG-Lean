[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine original HLL master fluctuation threshold on a nonflat Dirac stratum

This connects the exact native nonlinear full-rank vacuum manifold and its local Dirac reduction to the actual original unweighted scalar/vector master at the quantum fluctuation scale. On a maximal constant-rank stratum with actual skew constraint bracket rank 2s>0, the tangent master has s genuine oscillator pairs with strictly positive zero-point threshold, m=4N_v−2s commuting constraints, and 2N_v+s residual canonical degrees. A positive normalized **threshold** limit of the actual unmodified master heat filter realizes the matching residual Hilbert space. It is NOT a common zero of the original positive dust Hamiltonians, a redefinition of their dynamics, or an identification of this threshold with the global original master ground energy. The limits are ordered.

## 1. Real linear constraints at an exact physical classical nonflat point

Fix one finite original native graph and a point of the real regular constant-rank stratum established in canonical-dust-extensive-nonlinear-dirac-tangent.md. There every original signed constraint vanishes, the actual regular Gauss-reduced phase-space dimension is 2d=12N_v, all k=4N_v scalar/vector differentials independent, and their true skew Poisson matrix has rank 2s. Use the constraint list W consisting of original C and the original vector rows with the fixed 1/2 normalization in M_CD=sum W_r*W_r. The true covariant vector output is trivialized by an orthogonal internal frame at the regular reference point: its sum of three squared norms is unchanged. Equivalently use original orthonormal color components in the actual regular local gauge bundle chart. At a constraint-zero point, differentiation of any such frame factors multiplies zero. An invertible coframe material dressing used for the earlier classical rank computation is only a change of coordinates on the constraints, not a change of their squared norm here. Thus it preserves rank but we use the *actual master norm* to define the oscillator scalings below.

Let ℓ_r be the corresponding real linear tangent covectors. In a real Darboux fluctuation chart quantized with dimensionless [q_j,p_l]=i δ_jl, denote their actual linear Weyl operators by the same ℓ_r. They obey

    [ℓ_r,ℓ_l]=i Ω_(r,l) I

on the Schwartz core. Here Ω is the actual Poisson matrix with the fixed microscopic action/calibration appearing in the chosen tangent fluctuation variables. Its numerical factors from the original matter/vector coefficients are not dropped. Its rank is 2s; its congruence to the previous material-coordinate skew matrix is boundedly invertible at the fixed regular point and uniformly so on the small near-isotropic classical branch neighborhood. In particular the extensive original bracket rank lower bound remains valid.

## 2. Genuine original fixed-Planck unweighted master limit

Keep microscopic ħ₀ fixed, use auxiliary t ħ₀ and balanced √t regular fluctuation widths about this EXACT classical common zero. Use the actual invariant tree/momentum-frame Gauss-packet identification I_t from the prior flat-linearized proof, now in the smooth regular local chart about the given nonflat reference point. It is uniformly bounded, asymptotically isometric on tangent Schwartz tests and has exact finite-spin test range after the same broad cutoffs. The original covariant output bundle identification and all localized genuine AL volume-root and polynomial spin-tail estimates apply (the reference point has a fixed regular margin). Each original W_aux and its formal adjoint has vanishing classical constant term and actual leading √t ℓ_r action on a dilated Schwartz vector, with O_f(t) difference. At this nonflat point both connection and momentum differentials may contribute; retain both as the genuine Weyl linear symbol, without making them commute. Fixed compositions on the bounded dilated Schwartz classes have the same controlled expansions. Exact Λ=0 homothety gives W_phys=t^-1/2 W_aux, so the literal original physical words converge to ℓ_r.

The original actual unweighted master M_CD is the positive represented closed form of Σ||W_r||². On actual finite-spin tests its action is the sum of the genuine complete signed-adjoint products, consequently

    || M_CD I_t f − I_t (Σ_r ℓ_r²) f || → 0

for each tangent Schwartz f, with the true operator order. No weight by output inverse volume or reordered Brown absolute root is used. The positive tangent Σℓ_r² has the natural selfadjoint quadratic realization with Schwartz graph core, established below by its elementary canonical oscillator normal form. For z nonreal the genuine resolvent intertwining follows from

    (M_CD−z)^(-1) I_t (M_tan−z) f − I_t f
      = (M_CD−z)^(-1) [I_t M_tan f−M_CD I_t f] → 0.

The dense image of the limiting core under M_tan−z and uniform boundedness then extend this comparison to every tangent Hilbert vector; the resolvent algebra gives intertwining of bounded C_0 functions. In particular heat filters exp(−τ M_CD), τ>0, converge in this actual packet sense. This does not presume an unrestricted common first/second moment domain or strong commutation of any original signed constraints.

## 3. Exact canonical normal form and its nonzero lower energy

Use a real **orthogonal** change of the k constraint-component coordinates to bring their real skew Ω to s standard two-by-two blocks with positive frequencies ω_a>0 and m=k−2s null coordinates. Orthogonality is important: Σℓ_r² is unchanged EXACTLY as an ordered quadratic expression even for noncommuting linear operators, because the summed two-index coefficients are the identity, with no arbitrary positive quadratic metric substituted. After sign choice, the paired operators have [ℓ_(2a−1),ℓ_(2a)]=i ω_a and all other cross brackets vanish. Each pair, divided by √ω_a, forms a genuine canonical pair on the tangent symplectic space. The remaining m independent linear null forms mutually commute and are symplectically orthogonal to those pairs. Ordinary finite-dimensional real symplectic linear algebra extends the pairs and these isotropic linear forms (with conjugates) to a full Darboux basis, implemented on the actual tangent Schrödinger L² space by the linear metaplectic unitary.

In this basis the unmodified actual tangent master is exactly

    M_tan = Σ_(a=1)^s ω_a(q_a²+p_a²) + |x|² ,

acting as identity on residual coordinates y∈R^(d−s−m). Here oscillator q_a,p_a satisfy [q_a,p_a]=i; the null x∈R^m appear by multiplication, and their conjugate momenta are absent. There are exactly d−s−m=2N_v+s residual canonical pairs, in agreement with the true local *classical* Dirac quotient dimension found above. This identification uses the full original independent constraint list and its original squared norm. In particular it is not based on selecting TT modes or ignoring constraint components.

The standard harmonic oscillator spectral basis has eigenvalues 2n+1 for q²+p². Tensoring its finite product with multiplication by |x|² and identity on y gives a positive selfadjoint operator, and Schwartz functions form its graph core (oscillator basis truncation and compact/smooth approximation of the residual multiplicative variables suffice). Its strictly positive threshold is

    E_* = Σ_(a=1)^s ω_a = (1/2) Tr |iΩ| > 0.

If m=0 this is a genuine tangent oscillator-ground eigenvalue with the residual unrestricted Hilbert multiplicity; if m>0 the null multiplication contributes a continuous lower threshold, not an L² zero-x eigenstate. In neither case is 0 in the tangent master spectrum. The finite-rank compression of Ω to the disjoint original scalar/vector pairs in the extensive rank proof supplies a quantitative extensive lower bound for E_* at those native branches or sufficiently close points in their maximal-rank stratum. Indeed the trace norm of a compression does not exceed the full trace norm; each actual selected two-by-two real skew block in the material-coordinate matrix contributes twice its absolute bracket. If that material matrix is S Ω S^T, the genuine block-diagonal frame/normalization matrix S is bounded uniformly near the isotropic branch, and ||S Ω S^T||_1≤||S||²||Ω||_1. Thus E_*≥C^-1 Σ_selected |ω_(local pair)|≥c N_v|ε_n| with the physical calibration factors on the fixed-native-frequency sequence. At the nearby constant-rank stratum choose its center close enough to preserve each of those finitely many pair bounds. No uniform positive threshold as ε_n→0 or smooth physical refinement is inferred.

In particular the true original packet spectral measures of the unweighted master at this fixed nonflat geometry have asymptotically zero weight in any bounded spectral band strictly below E_*, by the proved bounded spectral-function intertwining and a continuous upper cutoff. This statement is a tangent diagnostic about these actual regular fluctuation states, not an assertion that the global original M_CD spectrum is bounded below by E_* (other actual states, including degenerate zeros, exist). Nor do we compare the two positive physical clocks by treating noncommuting constraint components as ordinary simultaneously measured numbers.

## 4. Positive renormalized original master heat threshold pairing

In the canonical factorization write tangent f(q,x,y) with oscillator q∈R^s, commuting null coordinates x∈R^m and residual y∈R^(2N_v+s). Let f_0(x,y) be its partial inner product in q with the normalized s-oscillator ground product. Define g_0 similarly. For Schwartz tests the exact actual heat-filter intertwining and oscillator normal form prove the positive ordered pairing

    lim_(τ→∞) e^(τ E_*) (τ/π)^(m/2)
               lim_(t→0) <I_t f, exp(−τ M_CD) I_t g>
       = integral conjugate(f_0(0,y)) g_0(0,y) dy.

For the proof take t→0 for each fixed τ using §2. After multiplying by exp(τ E_*), all excited oscillator components decay in operator norm at least exp(−2τ min_a ω_a). Even after the fixed polynomial τ^(m/2) normalization these terms go to zero at the selected fixed point. The ground component gives integral exp(−τ |x|²) conjugate(f_0(x,y))g_0(x,y) dxdy, and x=u/√τ gives exactly the stated normalized positive limit by Gaussian dominated convergence and Schwartz decay. For m=0 omit the null integration and polynomial factor. This limit is not an interchange of uncontrolled high-spin and heat time; choosing a diagonal on finite tests would require choosing t small enough AFTER fixing τ and its exponential normalization. Reversing the limits could select entirely different original low-energy states, and is not allowed by this proof.

Quotient by the null vectors f_0(0,y)=0 and complete. The resulting positive threshold Hilbert is L²(R^(2N_v+s)); its surviving tangent Weyl pairs have their usual representation. The number of surviving canonical pairs exactly matches the classical local Dirac quotient above. This is an actual fluctuation-scale spectral-threshold diagnostic of the ORIGINAL, unmodified unweighted master heat filter. The factor exp(τ E_*) is only the normalization of this limiting pairing, not a constant subtracted from the original physical Hamiltonian or a new zero of it. In particular oscillator zero-point energy remains a true nonzero threshold of the original tangent master, not a solution of the full physical constraints. Nothing here asserts that the state's original positive Gaussian/Brown Hamiltonian vanishes, that this threshold defines the unique physical Hilbert of the full LQG, or that full nonlinear quantum constraint/Dirac quantization follows.

Verification: Lean checks exact degree/rank counts and oscillator energy bookkeeping; the true original balanced-word/resolvent limit, symplectic oscillator factorization and ordered heat-pairing limit are analytical results on the genuine prior regular graph calculus.

## 5. The genuine original Gaussian clock does NOT retain this threshold reduction at finite proper time

The above threshold Hilbert is a positive spectral diagnostic of the actual master, not automatically a subspace preserved by the original physical clock. At the exhibited nonflat stratum there is a true nonzero scalar–vector entry of Ω. Thus at least one original scalar linear form has a nonzero component in the oscillator sector: if every scalar lay entirely in the commuting null constraints, all their brackets with the constraints would vanish. We prove a genuine clock-induced departure from the master-minimum oscillator sector at the fluctuation scale, with a controlled comparison to actual unrestricted original Gaussian evolution, not a hypothetical substituted oscillator Hamiltonian.

### Actual Gaussian tangent positive sum and its core

Use the already specified balanced √t Gauss fluctuation lift on the exact nonflat zero. The true local Gaussian S_G=T_G*T_G intertwines on Schwartz tests with ℓ_(C,v)^4 by the complete finite original signed-adjoint products. As in the flat fluctuation proof, each nonnegative limiting multiplication/quadrature fourth power is self-adjoint with Schwartz core (a real linear quadrature is unitarily a coordinate, up to scale). Core resolvent comparison and the uniform high S_G moment bound give the true root action limit h_G→|ℓ_(C,v)| in norm on the lifted Schwartz core. These scalar linear forms need not mutually commute at this nonflat point.

The tangent positive Gaussian sum A=Σ_v |ℓ_(C,v)| on Schwartz nevertheless is essentially self-adjoint there. Let N=1+Σ_j(q_j²+p_j²) be the ordinary positive harmonic comparison on the complete tangent Schrödinger space. Each nonzero real linear quadrature can be aligned by a passive orthogonal symplectic rotation to c q_1, with N invariant under its metaplectic unitary. Thus |||ℓ| f||=||ℓ f||≤C||N^(1/2)f||≤C||N f||. The form commutator estimate required by the standard Nelson commutator theorem (the same general theorem used previously from 1805.08644 App.C) follows directly in the rotated chart. Multiplication by |q_1| commutes with all terms of N except p_1², and integration by parts in its two quadratic pairings gives

    |<|q_1| f,p_1² f>−<p_1² f,|q_1| f>|
        ≤ 2 ||f|| ||p_1 f||.

Indeed the weak derivative of |q_1| is bounded sign(q_1); the term |q_1| |∂_1 f|² is real and cancels. This needs no second strong derivative of |q_1|. Both actual pairings are finite on Schwartz, and the integration by parts is the ordinary H¹ weak identity. Summing the finite number of linear forms gives the required C<f,N f> commutator bound. Hence the positive symmetric sum closes essentially self-adjointly and is the actual positive form-sum realization of A. Schwartz is a graph core, even with noncommuting local absolute quadratures.

The genuine original physical Gaussian H_G is the true positive closed form sum of its local roots; on finite spin tests its action equals their sum. The root comparison therefore gives ||H_G I_t f−I_t A f||→0 on the actual tangent core. The same core resolvent argument as for M_CD proves strong intertwining of compactly supported continuous functions. For exp(−i T H_G/ħ₀) use first fixed energy cutoffs then remove them with the uniform norm bound on H_G I_t f for Schwartz f (high-energy spectral norm is at most R^-1||H_G I_t f||), and density. Thus actual unfrozen original Gaussian evolution intertwines strongly with the tangent A evolution at each fixed physical T. No common form-core or spectral claim about the nonlinear Brown sum was needed for this conclusion.

### Exact non-invariance of the tangent oscillator vacuum

In the canonical constraint coordinates of §3, each scalar ℓ_(C,v) is a real linear combination of oscillator q,p and commuting null x, and does not act on residual y. The tangent A is therefore fibered in x and acts identically on y. More explicitly each absolute scalar operator is decomposable in x and the positive sum has the corresponding decomposable form realization. For fixed x its oscillator fiber is

    A(x)=Σ_v |ℓ_(C,v)^osc + a_v·x|.

The same harmonic comparison proof on the oscillator Schwartz space (a fixed scalar displacement of the multiplication |q| leaves its derivative bound unchanged) proves the self-adjoint sum here as well. This agrees with the form direct integral by the full tangent ESA. Since each summand changes under the scalar displacement by a bounded operator of norm ≤|a_v·x| using its own self-adjoint spectral calculus, A(x)−A(0) is bounded with norm ≤C|x|. Its unitaries are accordingly strongly norm-continuous in this parameter for fixed T, with difference bounded by C |T| |x|/ħ₀.

Let Ψ_0 be the normalized product of ordinary oscillator ground Gaussians, which has the same unitarily invariant Gaussian form for all positive ω_a. We claim Ψ_0 is NOT an eigenvector of A(0). Select a nonzero oscillator scalar linear form and apply an orthogonal symplectic oscillator rotation aligning it to c q_1, c≠0, while preserving Ψ_0 up to phase. The corresponding absolute term |c q_1| Ψ_0 has a strict jump in its first q_1 derivative across q_1=0. Other scalar terms with purely positional oscillator linear form proportional to q_1 add jumps with the same positive sign. Terms with purely positional nonproportional nonzero linear form are smooth in a neighborhood of a generic point of the hyperplane q_1=0: choose a point off the finitely many other hyperplanes; their union does not contain this hyperplane. When there is only one oscillator, all purely positional forms are proportional or zero.

Any remaining term whose linear form has a nonzero oscillator momentum coefficient is smooth when applied to Ψ_0. Indeed rotate positions orthogonally to align its b·p part with |b|p_1. The real position terms can be removed by unitary multiplication by a quadratic phase in q_1 and its transverse coordinates: the linear operator is unitarily equivalent to |b|p_1, so its absolute is unitarily equivalent to |b||p_1|. The phase-conjugated Gaussian is Schwartz; partial Fourier transform in q_1 followed by the multiplier |ξ_1| still has integrable moments of every order in ξ_1 and all transverse Schwartz derivatives. Its inverse partial Fourier transform is smooth in every coordinate; restoring the smooth phase preserves this. This is an actual operator absolute-value calculation, not simply applying |a·q+b·p| as a classical symbol.

Thus the finite sum A(0)Ψ_0 has a genuine uncanceled first derivative jump on the selected generic hyperplane patch. Every term is a continuous function there and Ψ_0 is smooth and nonzero. A scalar multiple of Ψ_0 cannot equal this sum in L² (continuity gives equality as functions, then the nonzero derivative jump contradicts smoothness). The ground is in the Schwartz domain of the true tangent A(0), so

    p(T)=||(1−P_0) exp(−i T A(0)/ħ₀) Ψ_0||² > 0

for every sufficiently small nonzero physical T, where P_0 is the full oscillator-ground projection. In fact the norm of the projected difference divided by |T| tends to ||(1−P_0)A(0)Ψ_0||/ħ₀>0 by the actual strong generator derivative. This is an exact tangent physical time statement, not a claim that a non-smooth formal trajectory crosses a singular volume.

### Transfer to actual unmodified original clock and actual master spectral readout

Choose any normalized residual Schwartz wavefunction ψ_y. For m>0 let g_δ(x)=δ^(-m/2)g(x/δ) with g normalized Schwartz, δ→0; when m=0 omit it. The initial tangent state is

    f_δ = Ψ_0 ⊗ g_δ ⊗ ψ_y .

Its actual tangent master spectral distribution tends to the threshold E_* (the oscillator is in its exact ground and |x|²→0). Fix a small positive physical T with p(T)>0 as above. By the unitary difference bound C|T||x| and concentration of g_δ, the evolved tangent vector differs in norm by O(δ) from exp(−iT A(0)/ħ₀)Ψ_0 ⊗ g_δ ⊗ ψ_y. Hence its oscillator-excited probability tends to p(T). Every excited oscillator sector has actual master energy at least E_*+2 min_a ω_a, irrespective of x.

Let Δ=min_a ω_a>0 at this fixed actual nonflat point. Choose a bounded nonnegative continuous master spectral effect b(E) equal to zero below E_*+Δ, equal to one for E≥E_*+2Δ, and 0≤b≤1 in between. It can be written as 1 minus a C_0 function on the positive energy axis, so the actual master strong intertwining of §2 applies. The tangent initial expectation of b tends to zero as δ→0, while the evolved expectation has liminf≥p(T)>0. (Initial probability in any fixed spectral strip around E_* also tends to one by the null squeeze; continuous lower cutoffs give the same statement in the actual comparison.) For each fixed δ, the normalized actual original finite-graph vectors I_t f_δ and their unmodified actual Gaussian unitary evolutions have precisely the preceding probe expectations in the t→0 limit, by the genuine strong unitary and master spectral intertwining. Thus, in the original fixed-Planck microscopic theory,

    lim_(δ→0) lim_(t→0) <ψ_(t,δ), b(M_CD) ψ_(t,δ)>=0,
    liminf_(δ→0) lim_(t→0) <U_G(T)ψ_(t,δ), b(M_CD) U_G(T)ψ_(t,δ)> ≥ p(T)>0.

All states are normalizable actual finite-spin preparations initially, with the unmeasured original physical clock propagated without any intermediate threshold reset. The bounded effect is the true original master spectral function, not a bare oscillator projection inserted in the full state. The order of limits is essential; δ can be fixed first and t chosen afterwards, or a suitable diagonal chosen after the desired errors. T is fixed independently of both limits, but may depend on the selected nonflat graph point and its positive tangent frequency gap.

This proves that the nonzero-threshold Dirac tangent representation above is not preserved by the genuine original Gaussian clock in its actual controlled high-spin physical dynamics: the master measurement develops a genuine positive excitation probability above the oscillator threshold. It does not assert that the original global master ground states leave their zero eigenspace, that every physical state leaks, or that the original full finite-volume Hilbert has a literal threshold at E_*. It identifies a specific actual discrepancy in the nonlinear nonflat fluctuation reduction, not a modification of the actual Hamiltonian or a conjecture about the continuum physical clock.
