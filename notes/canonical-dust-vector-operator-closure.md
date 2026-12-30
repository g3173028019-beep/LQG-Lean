[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine fixed-graph essential self-adjointness of the original HLL vector square and exact common Gaussian/Brown kernel implication

There is a domain upgrade available at fixed physical Planck constant and fixed finite cubic graph that is stronger than the previous regular semiclassical constraint bracket recovery. The actual original HLL vector words, unlike the full nested Lorentzian scalar, contain only ONE commutator with the original AL volume. The cubic flux operator has a quadratic spin-bound commutator with a fundamental holonomy; a direct operator half-Hölder bound lowers this to LINEAR growth for the actual volume commutator even at singular volume eigenvalues. As a result the positive vector-square algebraic operator is essentially self-adjoint on the true finite spin tests. In particular a genuine exact common zero state of the two original closed positive clocks is a genuine closed scalar AND vector zero state, not merely distributionally vector-square zero. This addresses a substantial original domain issue while leaving the full scalar signed primitive closure, anomaly algebra, and actual nonzero-volume vacuum existence distinct.

## Original finite-band vector growth, including degenerate volume blocks

Use the full finite-graph holonomy Hilbert space and its finite spin-network direct sum D, before Gauss restriction so the individual covariant color components have their natural target. Let P_J cap all spin labels by J. Constants here depend on the finite graph, β and fixed microscopic ħ, not on J. At a vertex the signed AL volume precursor Q_v is a real self-adjoint finite-block cubic flux polynomial, built from the original distinct oriented edge generators with the original orientation signs. Physical fixed factors are harmless. The actual local volume V_v is a fixed constant times |Q_v|^(1/2). Each angular generator has norm ≤C(1+J) on D_J. Multiplication by a fundamental holonomy entry shifts any affected spin by bounded steps, and its commutator with each left/right angular generator is bounded: it is multiplication by that matrix entry's invariant derivative. This remains true for inward/outward generators at either endpoint, through the usual left/right regular representations. Consequently the exact cubic product commutator expands into terms each having two angular factors and one bounded entry derivative. For a bounded finite holonomy word X of fixed spin-shift width, the genuine rectangular map X:D_J→D_(J+r) satisfies

    ||Q_v|_(J+r) X−X Q_v|_J|| ≤ C_X(1+J)^2.

Here the two Q-blocks are genuinely self-adjoint finite matrices, and all original output spins are included; the estimate is not a compression of X that throws away boundary channels.

We need a bound for the square root of the absolute value across these TWO Hilbert spaces, not a scalar Lipschitz estimate away from zero. It follows directly by resolvents. For self-adjoint finite A,B and any rectangular X put d=||AX−XB||, x=||X||. For t>0 let F_t(A)=A²/(A²+t²I). The identity F_t(A)=I−(t/2i)[(A−it)^−1−(A+it)^−1] and the rectangular resolvent identity

    (A−z)^−1 X−X(B−z)^−1 = −(A−z)^−1(AX−XB)(B−z)^−1

give ||F_t(A)X−X F_t(B)|| ≤ min(2x,d/t). (The individual F_t are positive contractions, and each resolvent norm is ≤1/t.) Scalar spectral calculus gives |A|^(1/2)=c ∫₀^∞ t^(−1/2) F_t(A) dt, with the same finite positive normalization c for A and B. This follows already by rescaling the scalar integral for each eigenvalue. Split the rectangular difference integral at t=d/x when x,d>0; the two integrals give at most a constant times sqrt(xd). If d=0 each F_t intertwines exactly, and x=0 is trivial. Thus

    || |A|^(1/2)X − X|B|^(1/2) || ≤ C sqrt(||X|| ||AX−XB||).

This proof is dimension-independent, with no lower eigenvalue or volume-gap assumption even at exact AL annihilation sectors. Applying it to the actual finite Q blocks proves ||[V_v,X]P_J|| ≤ C_X(1+J). The same bound holds if the volume is the finite sum of all original V_v, since the graph is fixed and finite.

The published original HLL vector components D_{a,v}=C_{a,v} used throughout this project are the finite sum of bounded signed clover holonomy factors contracted with the original one-coframe factor h_e[h_e^−1,V_v], with its fixed coefficients and inserted Lie algebra matrices. There are NO nested K insertions in these vector words (those belong to the Lorentzian scalar). The actual formal adjoints reverse these same bounded holonomy factors and the one volume commutator, so have the same growth and bounded spin shift. Therefore the actual vector column W₀u=(D_{a,v}u/2)_{a,v} and its finite-word formal adjoint W₀^† satisfy

    ||W₀P_J|| + ||W₀^† P_J^target|| ≤ C(1+J),
    W₀ D_J ⊂ D_(J+r)^target,   W₀^† D_J^target ⊂ D_(J+r),

for fixed finite C,r. The true target is a finite direct sum of the original finite-graph Hilbert space, with the natural covariant index action. This is essential: the same assertion with growth O(J^(3/2)) from bounding V directly would not suffice for the subsequent analytic-vector argument.

## Dense analytic vectors and actual essential self-adjointness of the vector square

On the doubled Hilbert space K⊕K^m define A₀(u,w)=(W₀^† w,W₀u) on D⊕D^m. It is densely defined symmetric and preserves the union of finite spin spaces. The above bound yields ||A₀P_J^double||≤C(1+J), and every application shifts the cap by at most r. Every finite spin vector φ∈D_J^double therefore obeys

    ||A₀^n φ|| ≤ C^n ∏_(k=0)^(n−1)(1+J+rk) ||φ|| ≤ C_J^n n! ||φ||,

because each factor is at most (1+J+r)(k+1). Hence every such finite vector is analytic for the symmetric A₀. The standard analytic vector theorem gives its unique self-adjoint closure A. The graph norm of the doubled minimal operator separates into the two original graph norms, so A has off-diagonal entries W=closure(W₀) and closure(W₀^†)=W*. No hidden choice of self-adjoint extension of the signed vector components is used.

For completeness the algebraic positive S₀=A₀² on the same finite test domain is also essentially self-adjoint, even though its powers grow like (2n)! and we cannot simply assert ordinary analytic vectors for S₀. To see this let ξ∈ker(S₀*+I), and fix any finite analytic φ. Since A₀^n φ stays in the same union of finite spin subspaces, one has

    〈ξ,A₀^(n+2) φ〉 = −〈ξ,A₀^n φ〉   for every n≥0.

For f(t)=〈ξ,e^(itA) φ〉 the analytic-vector estimate gives convergent local differentiation, so this recurrence gives f''(t)=f(t) near zero, for either inner-product convention with the usual i²=−1. The same positive analytic radius for φ under e^(it₀ A) follows from spectral commutation of A powers with that unitary, so f is real analytic along the ENTIRE real line. The differential identity extends by analyticity; hence f is c cosh t+d sinh t. It is also bounded on all real t by ||ξ||||φ|| because the exact A evolution is unitary. Both coefficients must vanish, so 〈ξ,φ〉=0 for every finite φ, and ξ=0. Therefore (S₀+I)D^double is dense. Since S₀ is nonnegative symmetric, its closure has closed range for S+I (by ||(S+I)u||≥||u|| and graph closure), so that range is all K⊕K^m; this implies self-adjointness of the closure, and it equals the known positive A² extension. Restricting this block-diagonal statement to the first component proves the genuine algebraic vector square

    Y₀=W₀^†W₀=(1/4)Σ_(a,v) D_(a,v),0^† D_(a,v),0

is essentially self-adjoint on D, with true closure Y=W*W. Its kernel is exactly ker W, i.e. every separate actual closed vector word annihilates it. No spectral gap is needed. The invariant sum Y₀ commutes with Gauss averaging on finite spin tests, and the projection preserves those tests. Its essentially self-adjoint restriction to the Gauss Hilbert space follows also directly by projecting the dense range of (Y₀+I) onto that space. All these conclusions concern the original finite graph and fixed Planck, not a graph-changing vector definition or continuum physical Hilbert space.

## Consequence for the genuine joint positive physical Hamiltonian kernel

Retain the actual original chosen minimal closed signed radicands T_G,v, T_B,v of the previous domain audit. On the common finite tests their symmetric polynomials are exactly T_G,v,0=C_v,0^† C_v,0 and T_B,v,0=T_G,v,0−Σ_a D_(a,v),0^†D_(a,v),0/4. The represented physical Gaussian/Brown fourth roots and their actual positive form sums H_G,H_B use these closed primitive domains, not a different squared-root ordering.

Let ψ be a genuine common zero vector of H_G and H_B in the Gauss Hilbert space, including the exact domain conditions of their closed positive realizations. By nonnegative form-sum characterization it lies in every actual closed signed primitive kernel. The Gaussian kernel implication already proved through its positive Friedrichs comparison gives C_v ψ=0 for every actual closed signed scalar word. Independently, since the two actual closed signed primitives are closures of symmetric finite words, for every finite Gauss test φ,

    〈ψ,T_G,v,0 φ〉=0,   〈ψ,T_B,v,0 φ〉=0.

Subtract and sum to get 〈ψ,Y₀φ〉=0. Previously this established only a distributional vector-square condition; essential self-adjointness just proved now implies ψ∈Dom Y and Yψ=0. Positivity Y=W*W then gives Wψ=0, including the actual closure domains of EVERY original covariant vector component. Thus on this fixed graph and fixed physical action scale

    ker H_G ∩ ker H_B ⊂ ker M_CD,

where M_CD is the previous genuine original common scalar/vector positive master form. It is an exact true operator inclusion, not merely a vanishing expectation on a finite packet or a classical regular branch equality. For vectors in the common finite spin tests the reverse already follows directly from the polynomial definitions. For arbitrary closed-domain vectors, the reverse may require a separate scalar signed primitive core/extension theorem and is NOT asserted. Nor does this prove the scalar nested K operator is essentially self-adjoint, exact quantum Ward algebra, existence of a genuine regular nonempty common kernel, or generic Brown free stability. It does remove one precise vector-domain obstruction to identifying the true common zero sector. The key is the actual single-volume-commutator linear growth across all spin and volume blocks, not a presumed common fractional form core, nor excluding degenerate spins from the original physical Hilbert space.

**Proof scope:** Lean checks the exact spin-factor growth bound, signed primitive subtraction and squared-positive norm consequence. The actual rectangular half-Hölder resolvent estimate, true vector word linear growth, analytic-vector theorem, bounded-unitary proof of square essential self-adjointness, Gauss restriction and joint actual kernel implication are the analytical proof above.
