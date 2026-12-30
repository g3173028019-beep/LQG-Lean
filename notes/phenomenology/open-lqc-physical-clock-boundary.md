[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original open k=-1 LQC: exact infinite-volume limit-circle boundary and physical volume-moment obstruction

CP13 independent established cosmology branch. Primary source K. Vandersloot, [arXiv:gr-qc/0612070](https://arxiv.org/pdf/gr-qc/0612070), exact B(v), weighted finite difference and diagonal curvature term Eqs. (71)–(77), positive-frequency construction (78)–(79), volume expression (80) and continuum Fourier-profile expression (81). The paper says the combined scalar-clock operator is self-adjoint but neither states an infinite-volume extension boundary condition there nor provides an essential self-adjointness proof. We use **its exact original operator**, not a matter insertion or new quantization. The result determines its infinite-lattice domain and physical volume tail. Companion Lean checks finite phase correction/flux algebra; the operator and moment proofs are analytical.

## 1. Exact original weighted recurrence

Let κ=8 pi G, K>0, gamma>0, fiducial cell V0>0 fixed. Work on a v-lattice with step four and the original physical initial-data norm sum B(v)|ψ(v)|². The source's flat part is the standard original APS weighted second difference (the lowering term understood as v-4, consistent with C⁻=C⁺(v-4) and their explicit equivalence to APS k=0). On any positive tail v>3, with n=v/4 (offset allowed), exact coefficients are

    B(v)=(3/2)^3 K v [(v+1)^(1/3)-(v-1)^(1/3)]³
         =K/v [1+O(v^-2)],
    C⁺(v)=3κK(v+2)/32 = A(n+1/2), A=3κK/8,
    C⁻(v)=A(n-1/2),
    Θ_(-1)(v)= -B(v)^-1 κ gamma² V0^(2/3) v^(1/3)/(6K^(1/3)).

The last expression is exactly Eq. (77) since its absolute-value difference is 2 on this tail. The reflected negative tail has the same structure. The original flat kinetic part is symmetric positive in this B norm, but the negative curvature diagonal now grows like -constant v^(4/3) after division by B.

For any fixed complex spectral parameter z of Θ, multiply (Θ-z)ψ=0 by B/A. The **exact** positive-tail recurrence becomes

    p_n(ψ_{n+1}-ψ_n)-p_{n-1}(ψ_n-ψ_{n-1})+q_n ψ_n=0,
    p_n=n+1/2,
    q_n=g n^{1/3} + z B(4n)/A,
    g=(4*4^{1/3}/9) gamma² V0^(2/3)/K^{4/3}>0,
    z B(4n)/A=(2z/(3κ)) n^-1+O(n^-3).

The B weight near infinity is comparable to n^-1. This is the source's original weighted wave function ψ itself, not the counting-measure amplitude; latter is sqrt(B)ψ.

## 2. Controlled true discrete WKB: necessary logarithmic phase correction

Put r=√g, h=g^{3/2}/24 and

    u_n^±=n^-1/3 exp[±i S(n)],
    S(n)=(3/2) r n^{2/3}+h log n.

This is not just a continuum differential equation approximation. The logarithmic factor is required at this curvature order: replacing discrete second difference by differential second derivative alone would leave a non-summable transfer defect. Treat u as smooth x function for the following exact Taylor estimates. Its phase derivative is r x^-1/3+h x^-1, its logarithmic amplitude derivative -1/(3x), and fixed derivatives up to order 6 satisfy |u^(j)|≤C_j x^-j/3 |u| on x±1. Direct differentiation gives

    x u''+u'+g x^{1/3}u
       =[-2 r h x^-1/3 + O(x^-1)] u.

For example the imaginary leading contributions cancel because x S''+(1/3)S' has no x^-1/3 term, and the amplitude derivative contributes (1/9)x^-1. Also

    u''''=(g² x^-4/3+O(x^-2))u,

from expanding its logarithmic derivatives; terms with a derivative of S' or with the x^-1 log correction are O(x^-2) or smaller. The exact discrete divergence expression is

    n(u_{n+1}+u_{n-1}-2u_n)+(u_{n+1}-u_{n-1})/2.

Taylor to fourth order for the even difference and first order for the odd gives

    n u''+u'+(n/12)u'''' + O(n^-1|u|),

where the even sixth derivative remainder is O(n sup|u^(6)|)=O(n^-1|u|) and the odd third derivative remainder O(n^-1|u|). The extra fourth derivative supplies (g²/12)n^-1/3 u, which cancels -2rh since 2rh=g²/12. The exact spectral correction q_n−g n^{1/3}=O(n^-1) remains summable after transfer. Thus the defect of each approximate column in the *actual* recurrence is

    R_n^±=O(n^-1 |u_n^±|)=O(n^-4/3).

The approximate Wronskian is

    p_n(u_n^+u_{n+1}^-−u_{n+1}^+u_n^-)
      =-2i(n+1/2)(n(n+1))^-1/3 sin(S(n+1)-S(n))
      → -2i√g ≠0.

Define the exact flux w_n=p_{n-1}(ψ_n−ψ_{n-1}); the exact state vector (ψ_n,w_n) has transfer

    w_{n+1}=w_n−q_n ψ_n, ψ_{n+1}=ψ_n+w_{n+1}/p_n.

Use the two WKB columns and their actual finite-difference fluxes to form M_n. Its first row O(n^-1/3), second O(n^1/3), determinant bounded away from zero. The exact transfer defect columns are (-R_n/p_n,-R_n); inversion at n+1 gives coefficient error O(n^-5/3), summable. Thus the exact coefficient vectors converge through an invertible infinite product, with tail error O(n^-2/3). Every exact nontrivial solution has

    ψ_n=n^-1/3 [c_+ exp(i S(n))+c_- exp(-i S(n))+O(n^-2/3)],
    (c_+,c_-) ≠ (0,0).

This conclusion holds for every fixed complex z, including each real eigenvalue. The phase S and leading powers are independent of z, and the remainder constants may depend on the solution/z. The actual counting-measure amplitude sqrt(B)ψ is of order n^-5/6. The discrete correction h is essential to the rigorous summable error; this is why simply sampling the continuum Bessel asymptotic is not sufficient.

## 3. Exact deficiency and spectrum

Every solution at a nonreal z is square-summable in the original B norm, since B|ψ|²=O(n^-5/3). Hence infinity is limit-circle by the standard Jacobi alternative. A regular left boundary on a half-line leaves one deficiency dimension in each half-plane, so its indices are (1,1), not essential self-adjointness on the natural finite-support domain. On a connected two-ended generic lattice both infinities are limit-circle, giving (2,2) on the full representative lattice. In orientation-reduced exceptional sectors there is the corresponding single-tail boundary condition. Any finite central degeneracy or disconnected endpoint can instead be treated with the actual separate connected components; this does not remove the limit-circle character of an infinite tail.

One must therefore specify an actual self-adjoint boundary condition at infinite volume (one real phase per separated tail, or a general allowed two-end unitary coupling), before taking the positive restriction and square root for the original physical scalar-clock dynamics. This is a statement about *essential* self-adjointness of the source's finite-support operator, not a denial that a self-adjoint extension exists.

A separated self-adjoint extension has compact, indeed Hilbert-Schmidt, resolvent: each half-line Green kernel is the product of its two square-summable counting-measure regular/boundary solutions at min and max indices, divided by a nonzero Wronskian at nonreal z. Both triangle norms are bounded by the product of their squared norms. Finite central joins and changes between self-adjoint boundary conditions have finite-rank resolvent differences (the difference solves the homogeneous deficiency equation), hence every extension of the connected finite-tail operator has compact resolvent.

Both signs occur infinitely often. After the actual density conjugation the spatial form on large n has kinetic coefficients ~a n² and negative potential ~-b n^{4/3}, with positive a,b. A smooth normalized counting-measure bump supported in [N,N+N^{1/2}] with discrete gradient squared sum O(N^-1) has kinetic energy O(N) and potential -c N^{4/3}. Take arbitrary numbers of such disjoint packets with buffer sites: their form is negative definite and can be made arbitrarily negative. Alternating-sign versions have kinetic ~4a N², positive dominating the negative curvature, with the same disjoint packet argument. All are finite-support domain vectors of every extension. Arbitrarily large same-sign form subspaces imply corresponding spectral projections have arbitrarily large rank by spectral minmax (or a dimension argument orthogonal to a hypothetically finite projection). The compact resolvent then yields genuine positive and negative eigenvalues accumulating only at ±infinity.

Consequently the positive-frequency physical scalar-clock states in a fixed specified lattice and extension are based on a **discrete positive spectrum**, not a continuous omega-normalized measure through all real frequencies as formally suggested by Eq. (81). An additional direct integral over distinct lattice sectors is not the fixed-lattice quantum dynamics considered here and does not remove the extension choice.

## 4. Actual finite physical norm does not imply finite volume

We can establish the exact moment threshold, not just an upper bound. For a nonzero solution on one tail,

    B(4n)|ψ_n|² =
       (K/4)n^-5/3 [ |c_+|²+|c_-|²
           +2 Re(c_+ bar c_- exp(2i S(n))) + O(n^-2/3)].

On large dyadic blocks N≤n≤2N, the exponential cross-phase has partial sums O(N^{1/3}). Indeed its phase increment is positive of order N^-1/3, monotone up to the same leading derivative, so sum by writing each exponential difference divided by exp(i delta)-1, whose inverse magnitude and total variation on the block are O(N^{1/3}). Applying ordinary summation by parts to n^{p-5/3}, the weighted oscillatory contribution is O(N^{p-5/3+1/3})=O(N^{p-4/3}); this is lower by N^-2/3 than the nonoscillatory block main order N^{p-2/3}. The remainder has the same lower relative order. Therefore the sum on each large dyadic block of n^p B|ψ|² is asymptotic to the strictly positive constant (K/4)(|c_+|²+|c_-|²) times sum n^{p-5/3}. The result:

    <|v|^p> finite iff p<2/3, for p≥0, on a nonzero eigenvector tail.

At p=2/3 there is a fixed positive asymptotic contribution per dyadic block; at p>2/3 it grows. Each nonzero physical eigenstate is nontrivial on at least one infinite tail (a finite-support exact eigenvector with a genuine nonzero edge would propagate zero back to all sites). Thus all genuine positive-frequency eigenstates have infinite mean physical volume, since volume is proportional to |v| and 1>2/3. This is independent of the self-adjoint boundary phase. It refers to the positive orientation/absolute physical volume; one must not interpret possible cancellation of signed v between two orientations as a finite positive volume moment.

Even finite-energy spectral superpositions have a sharp generic-time problem. Take a nonzero finite linear combination of distinct positive-frequency eigenspaces (within each degenerate eigenspace first collect one vector). In every tail its two leading WKB coefficients at scalar time phi are finite exponential polynomials

    C_±(phi)=sum_j exp(i omega_j phi) c_{j,±}.

The phases S(n) do not depend on the eigenvalue. Unless the whole combination is zero, at least one such polynomial on some infinite tail is not identically zero: distinct exponentials are linearly independent, and every nonzero eigenvector has a nonzero coefficient on some tail. Therefore the times when all leading coefficients vanish are contained in the discrete real zero set of one nonzero exponential polynomial. At any other scalar time the dyadic argument implies divergent physical mean volume. If at a particular time all coefficients vanish, the O(n^-2/3) remainder instead gives ψ=O(n^-1), counting-measure amplitude O(n^-3/2), and the first moment converges. Such cancellation times, if any, are isolated for a finite spectral sum. This proves a real failure of generic-time domain stability of the naive unbounded volume expectation on this finite spectral class, despite unit norm and bounded energy support.

## Physical interpretation and scope

The effective k=-1 expanding universe is curvature-dominated at large volume; its massless scalar clock has finite range to infinite proper time. The actual quantum operator's limit-circle spatial endpoint therefore has a physically relevant boundary datum: different choices determine different continuations of scalar-clock evolution across the infinite-volume endpoint. The spectral/moment theorem above derives this issue directly from the source's true difference equation, not from an effective-time analogy. It also exposes a distinction between apparent localization of a peak in finite numerical plots and finiteness of the actual unbounded volume expectation (source Eq. 80). Finite plotting/cutoff simulations may still correctly locate a bounce peak, and the theorem does not say the effective bounce fails. The source's wording self-adjoint is compatible with choosing an extension; the missing point for a fixed lattice is that the original core does not specify one uniquely. The formal continuum-frequency Fourier profile must be reconsidered for that chosen discrete spectrum. Infinite spectral superpositions could have stronger cancellations; we have proved a domain obstruction for actual eigenstates and nonzero finite spectral sums at generic clock times, not that every possible physical state has divergent mean volume or that no densely defined bounded geometric alternative exists.

The chosen original one-cell quantization is precisely the one in arXiv:gr-qc/0612070 with fixed V0 and gamma, not a claim across all k=-1 quantizations, negative cosmological constant, or full LQG. The finite Lean file does not establish the infinite asymptotic/deficiency result; the latter follows from the explicit controlled WKB and Jacobi operator analysis above.
