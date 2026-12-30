[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A nontrivial physical zero-energy rigging sector of the full coupled negative-exponential LQC constraint

**Model and scope.** Use the actual positive-volume, orientation-even, nonzero sector of the flat densitized difference operator of [Ashtekar and Singh, Eq. (2.45) and the potential insertion (4.22)](https://arxiv.org/pdf/1108.0893), coupled to the canonical scalar potential of [Cailleteau, Cardoso, Vandersloot and Wands, Eq. (3)](https://arxiv.org/pdf/0808.0190). Write the source potential as −U exp(λ_s √(8πG) φ) with U>0. This is the model used in CP13, not a decoupled approximation. Set c=√(12πG), a=λ_s√(8πG)/2, and absorb fixed volume units into q>0. The positive-volume lattice n=|ν|/(4λ) has auxiliary measure 1/n up to a fixed harmless constant. The two signs of triad orientation are already gauge identified. Every self-adjoint realization A of the CP13 minimal operator agrees on the finite-volume, compact-smooth-scalar core with

    C u_n = −∂φ² u_n + c² D u_n − q n² exp(2aφ)u_n,
    D u_n = n[(n+1/2)(u_{n+1}−u_n)+(n−1/2)(u_{n−1}−u_n)].

The prescription at n=1 is that of the source. Our test packets used for comparison vanish identically near that endpoint. The actual potential is retained, with its original sign. The escape estimates work for every a>0 off shell; for **a>c**, equivalently **λ_s>√6**, the open comparison channel intersects the physical zero surface transversally. This includes a range of the actual paper's exponential potentials, **not** its illustrated λ_s=1. This is an absolutely continuous *sector*, not the complete physical Hilbert space, and does not decide the preferred extension.

## 1. Sampling the original difference operator, with the volume unbounded

Let x=log n. On L²(R²,dx dφ) compare with H=−∂φ²+c²∂x², whose Fourier symbol is E(k,p)=p²−c²k² and group velocity v=(−2c²k,2p). Let S be sampling Sg(n,φ)=g(log n,φ). For smooth packets supported in x≥X>2, S is well-defined; we need not pretend it is bounded on unconstrained L². The exactly weighted Riemann sum gives

    | ||Sg||²−||g||² | ≤ C exp(−X)||g||²_H¹xL²φ.

Indeed the mesh Δ_n=log(1+1/n) differs from 1/n by O(n^-2). On consecutive mesh intervals, quadrature of |g|² incurs at most max Δ_n times ∫|∂x|g|²| dx. The weight difference likewise costs O(exp(−X)) times the quadrature bound, since n≥exp(X)−1 on contributing intervals. Integration in φ and Cauchy–Schwarz give the inequality, including vectors supported in a two-dimensional cone.

There is a stronger second-order stencil consistency estimate

    ||D Sg−S ∂x²g||_{aux} ≤ C exp(−2X) ||g||_{H⁵_x L²φ}.

For each n≥2 expand h(s)=g(log s,φ) at s=n for s=n±1 through degree three. The leading n²h''+nh' is exactly g_xx; the surviving odd term is nh'''/6. The fourth-derivative remainder carries coefficient O(n²). Derivatives h^(j) are s^(-j) times fixed linear combinations of ∂x^i g, 1≤i≤j. Hence the pointwise defect is at most C n^-2 times the local sup of the first four x derivatives on [log(n−1),log(n+1)]. The weighted sum of these suprema squared is bounded by the H⁵ norm squared: use the one-dimensional sup/mean estimate on each interval and its bounded overlap, with 1/n comparable to its length, and integrate in φ. The finite n=1 boundary makes no contribution on the above support. This is not the limit of a model with λ→0: the physical lattice, normalization and area gap stay fixed.

## 2. Exact wave operator for *each* full-lattice extension

In momentum space use the open set

    W = {v_x>0, v_x+a v_φ<0}.

For f with smooth compact Fourier support K⊂W, choose a real smooth compactly supported χ on the velocity plane, equal to one on a neighborhood of v(K), with support in v_x>δ, v_x+a v_φ<−δ for some δ>0. Set J_t f = S[χ(x/t,φ/t) f(x,φ)], t≥1, and u_t=exp(−itH)f. For every fixed t, J_t u_t has finite volume support, and compact smooth φ support in every component. It therefore belongs to the common core; applying A is exactly applying the original coupled operator. No finite-lattice self-adjoint operator, eigenvalue, or reflection boundary has been substituted.

All Sobolev norms of u_t are uniformly bounded. Away from v(K), u_t and any fixed number of its derivatives decay faster than every inverse power of t, uniformly in L² outside any neighborhood of the velocity support. This follows by Fourier integration by parts using the nonstationary gradient (x,φ)−t v(k,p); on compact velocity annuli outside v(K) the gradient is ≥δt, and for |(x,φ)|≫t it is comparable to |(x,φ)|. The same bound holds for χ-derivative supports after finitely many x,φ differentiations.

Now differentiate exp(itA) J_t exp(−itH)f in the auxiliary space. The norm of its derivative has an integrable bound:

* ∂tχ and commutators of the two continuum second derivatives with χ have rapidly decaying norms by the preceding nonstationarity; the uniform sampling estimate applies also to their derivatives.
* On the complete moving support the **actual** diagonal potential q exp(2x+2aφ) is O(exp(−2δt)). It gives an exponentially integrable norm after sampling.
* The full off-diagonal volume shifts incur just the D−∂x² error above, O(exp(−2δt)). The extra single mesh at either edge of the support has already been included in that estimate.

For strong differentiation on a finite t interval the possible n form a finite set and all scalar supports fit in one compact interval; χ is smooth, so extension-domain or discontinuous-floor issues do not arise. Thus the limit

    Ω_A f = lim_{t→∞} exp(itA) J_t exp(−itH) f

exists. The propagated wave's norm discarded by χ tends to zero and the quadrature norm error tends to zero, proving ||Ω_A f||=||f||. Different permissible χ give the same result by nonstationary phase. One may therefore use common cutoffs for finite sums and extend to a linear isometry from Fourier L²(W). Shifting t by any fixed real s changes χ_t to χ_{t+s}, which is still one on a uniform velocity neighborhood for all large t; the same small-tail estimate gives the exact intertwining exp(−isA)Ω_A=Ω_A exp(−isH). Hence the closed range reduces A, and A restricted to this range is unitarily equivalent to multiplication by E on L²(W). The image Ω_A can depend on the extension. This proof requires neither an extension-independent resolvent nor wave-operator completeness.

## 3. Rigging at zero and physical asymptotic readings

On W, k<0 and p<0. The comparison energy has nonvanishing p derivative, so its measure is absolutely continuous. For f,g with compact smooth Fourier support in W, the image test states have a smooth energy cross-density near E=0. Their regulated constraint average (normalizing by 1/(2π) in the gauge parameter) obeys

    lim_{ε↓0}(1/(2π))∫ exp(−εt²)〈Ω_A f, exp(−itA)Ω_A g〉 dt
       = ∫_{−∞}⁰ conjugate(f̂(k,ck)) ĝ(k,ck) dk/(2c|k|)      (a>c).

The equality follows from exact intertwining, the Gaussian approximate identity and the change of variables (k,p)→(k,E), *before* setting E=0. On the negative shell p=ck the wall velocity is 2ck(a−c). For a>c it is strictly negative. For a≤c this particular open escape cone contains no such zero-momentum sheet; the displayed conclusion is then unavailable, not a proof of an empty physical space. The positive semidefinite rigging form descends by its nullspace to a space with completion L²((−∞,0),dk/(2c|k|)). Indeed every compact smooth function of k on this half-line has a smooth lift in W by a transverse bump on E equal to one at zero. The image sector's physical normalization, infinite dimension and asymptotic scalar momentum (multiplication by p=ck) are therefore explicit, not inferred from mere inclusion 0∈essential spectrum. For real domains time reversal gives the conjugate *incoming* identification; its range need not be orthogonal to the outgoing one, and no doubling of the multiplicity is claimed.

These are actual spectral group-averaged states of the *full coupled operator*: only their asymptotic labels are free. They are not generic compact-φ, finite-volume preparations, and the equality does not say that two extensions have the same rigging map on the same auxiliary data, or that they give identical scattering. Nonzero-energy changes of the latter were known from CP13; on-shell extension selection, contributions from channels not escaping with x+aφ→−∞, and the shallow-potential physical sector remain open. The group parameter t is a constraint-averaging parameter, not cosmological proper time. The finite Lean leaf checks the exact centered-difference identities, sign and factor normalization, and the cone/null geometry. Sampling estimates, strong wave-operator existence and rigging are the analytic portion, not certified in Lean.
