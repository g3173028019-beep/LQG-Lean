[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original AWE Bianchi I: finite-volume regular-representation recovery with genuine polymer preparations

Primary source: Ashtekar and Wilson-Ewing, *Loop quantum cosmology of Bianchi type I models*, PRD 79 083535 (2009), arXiv:0903.3397, https://arxiv.org/pdf/0903.3397 . Eqs.(3.35)–(3.37) are the actual scalar-clock constraint, (4.2)–(4.3) the anisotropy-elimination map, and (4.10)–(4.12) the slowly varying Wheeler–DeWitt comparison. The rational anisotropy superselection sector is explicitly identified in the related original scheme-B analysis arXiv:1006.2369v2 Eq.(2.11). Here use a fixed finite positive-volume compression away from v=0 and the actual six shifts, not an alternative quantization. All spectral statements are finite-volume compression statements with the anisotropy group still infinite.

## 1. Why fixed polymer angular profiles do not have the naive strong large-volume limit

Use positive v=2+4n well above the orientation boundary, with multiplicative anisotropy orbit Q_{>0}² (irrelevant overall λ⋆ factors omitted). The actual AWE forward operator S_v on anisotropy data is the sum of the six unitary translations with group elements

    (r,s), (r,1), (s,r), (s,1), (1,s), (1,r),
    r=(v+4)/(v+2), s=(v+2)/v.

Both tend to 1 in the usual real topology, but not in the discrete group topology used in the Hilbert space ℓ²(Q_{>0}²). Each of the six elements is nonidentity; the six are distinct for each v>0 because r≠s (v+2)^2−v(v+4)=4. For every fixed pair of distinct elements in this list their ratio is nonidentity and tends to (1,1) in the real topology. Therefore each listed element and each such ratio eventually leaves every finite subset of the discrete group.

For any infinite discrete group, translations whose arguments leave every finite set converge weakly to zero in its regular ℓ² representation: test finitely supported vectors first, where the inner product eventually vanishes exactly, and then use density and uniform unit norm. Thus for every fixed f in the actual polymer anisotropy Hilbert space,

    T_(s,1) f ⇀ 0,   ||T_(s,1)f−f||²→2||f||²,
    S_v f ⇀ 0,       ||S_v f||²→6||f||²,
    ||S_v f−6f||²→42||f||².

The second norm limit follows because the six individual norm squares equal ||f||², while each of the cross inner products tends to zero. This is a strong obstruction to reading the real closeness of shifts as norm-closeness of their action on a fixed normalizable angular profile. It does not contradict the source's expressly slowly-varying continuum ansatz. Such an ansatz requires changing the preparation with the limit. We now show this can be done constructively in the exact polymer representation with simultaneous control of geometric logarithms.

## 2. Compensated fine-grid sampling in an actual rational sector

Fix any finite collection F of the exact anisotropy rational shifts from (3.36),(3.37); for example take every ratio needed by every row in a fixed finite band of positive v away from zero. Include their inverses. Let p_1,...,p_d be the finite list of primes occurring in these rationals, so F is contained in the free subgroup G=⟨p_i⟩ of Q_{>0}. Denote α_i=log p_i.

Take two distinct other primes P,Q not used in G. The ratio log P/log Q is irrational, since an integer relation would violate unique prime factorization. Therefore there exist positive arbitrarily small δ=|a log P−b log Q| with integers a,b, by integer approximation to an irrational number. Let t be the corresponding positive rational product of P,Q or its inverse, log t=δ. It is multiplicatively independent of G (its prime exponents are in the two other primes and not both zero).

Consequently each element in H=G×⟨t⟩ inside the actual orbit is uniquely represented by g=p_1^(x_1)...p_d^(x_d)t^m, x∈Z^d, m∈Z, with log g=α·x+mδ. The second anisotropy has an independent copy of the same subgroup. Let C_L=[−L,L]^d∩Z^d, N_L=|C_L|=(2L+1)^d.

For any smooth compactly supported continuum logarithmic anisotropy envelope f(X,Y), define its finite-support polymer preparation by

    (J_(δ,L) f)(g,h)
       = (δ/N_L) 1_(C_L)(x)1_(C_L)(y)
           f(α·x+mδ, α·y+kδ)

on H×H, and zero outside. Here g has exponents x,m and h has y,k. Since f has compact support, only finitely many m,k occur for each finite x,y. The apparent large logarithmic shifts from α·x and α·y are compensated by the independent fine indices m,k: the actual log geometry samples only the fixed support of f.

Every shifted δ-grid Riemann sum δ²∑_(m,k)|f(a+mδ,b+kδ)|² converges uniformly in a,b to ||f||²_L²(R²), by elementary compact-support and Lipschitz estimates (the offsets can be reduced modulo δ). Averaging over the N_L² box pairs gives

    ||J_(δ,L) f||²→||f||²,

as δ→0 independently of L. The same holds for inner products via polarization, and for squared norms after multiplying f by any fixed smooth function on its compact support.

## 3. Actual polymer shift and geometry intertwinement

For a rational shift (r,s) in F×F, let (u,w)∈Z^d×Z^d be its prime exponent vectors, and let τ_(r,s) be the regular real-log translation f(X,Y)↦f(X+log r,Y+log s) on L²(R²). The original polymer translation T_(r,s) simply shifts the finite exponent vectors by (u,w) while leaving the independent fine coordinates m,k unchanged. The sampled function itself is exactly the same on both sides of T_(r,s)Jf and Jτ_(r,s)f. The only difference is in the cutoff boxes: C_L×C_L versus their shifted copies. Their symmetric difference occupies a fraction O((||u||_1+||w||_1)/(2L+1)) of the product box. Uniform shifted-grid Riemann estimates for the sampled norm show

    ||T_(r,s) Jf−Jτ_(r,s)f||²
       ≤ K_f (||u||_1+||w||_1)/(2L+1),

for sufficiently small δ. Thus the error tends to zero as L→∞, uniformly over the chosen finite shift set. Since H is invariant under all shifts from G, there is no additional boundary contribution from the rest of Q_{>0}.

For every fixed bounded continuous function M(X,Y) (smooth for preservation of the test class), the corresponding physical log-geometry multiplication agrees identically on sampled vectors:

    M(log g,log h) Jf = J(Mf).

The log observable itself can also be compared on compact-envelope test states. Hence this is a simultaneous recovery of the regular shifts and the actual anisotropy geometry distribution. It is not simply an abstract almost-invariant Følner state with uncontrolled geometric position.

## 4. Finite-volume physical scalar-clock correspondence

Fix a finite v-band I⊂{2+4n} strictly away from v=0. Compress the actual original AWE gravitational scalar-clock operator Θ to this band (zero outside, Dirichlet at its two artificial edges), on the Hilbert space direct sum of anisotropy counting spaces. The finite number of rows have finite coefficients and only the actual six-shift translation combinations. Thus the compression Θ_pol is bounded self-adjoint, using the symmetric original constraint ordering and counting norm. Define Θ_reg by exactly the same volume coefficients and row structure with regular translations τ instead of T on L²(R²). It is also bounded self-adjoint: the reverse row shift is the inverse translation and carries the same conjugate coefficient. Both bounded spectra lie in a fixed compact interval [−M_I,M_I] by the finite row sum estimate. Neither compression is assumed globally nonnegative, because anisotropic gravitational kinetic terms can be indefinite.

Extend J diagonally over the finitely many volume rows. For every regular state vector f with all entries smooth compact-support functions, ||Jf||→||f||, and

    ||Θ_pol Jf−J Θ_reg f||→0

by the shift estimates above. Finite applications of Θ_reg preserve smooth compact support, so induction yields ||p(Θ_pol)Jf−J p(Θ_reg)f||→0 for each fixed polynomial p, using the uniform operator norms. Inner product convergence for polynomials follows. By uniform polynomial approximation on the common real compact spectral interval, for every continuous function F there is therefore exact convergence of physical spectral matrix elements:

    <Jf,F(Θ_pol)Jg>→<f,F(Θ_reg)g>.

Here the limiting sequence may choose δ arbitrarily small and L arbitrarily large, entirely within the actual rational orbit. Spectrally filtered scalar-clock preparations and their time evolution are obtained as follows: choose any continuous energy filter q(E) of compact support inside strictly positive E (so no issue at zero), and F_t(E)=q(E) exp(i t√E) for E>0, zero for E≤0. This defines a continuous bounded function on the whole compact spectral interval. The norm, transition amplitudes, and positive-frequency clock dynamics of those filtered band states converge from original polymer preparations to the regular anisotropy representation. The same is true for bounded smooth geometric phase multiplications and volume indicators inserted between two such filtered evolutions, by approximating the spectral functions by polynomials, using the exact sampled multiplication relation, and bounding errors in norm. This establishes a concrete finite-regulator correspondence for actual scalar-clock physical observations rather than just matching a local symbol.

The original source's Wheeler–DeWitt logarithmic differential limit further requires slowly varying envelopes and large three-dimensional volume; this packet does not establish that differential limit uniformly after removing the volume band. Crucially this recovery does not contradict the fixed-profile no-go in §1, because the actual polymer preparations necessarily depend on the regulators (and for changing volume band, the prime subgroup also changes). It does not assume an embedding into a globally self-adjoint full Θ, a hard spectral projector at zero, or a density of all normalizable polymer physical states in such prepared families. The exact finite-band constraint and its spectrally filtered positive clock are the claimed regime.

## Lean boundary

The finite target AWERegularAnisotropyBand.lean checks the actual ratio distinction, log sampling coordinate shift, and norm-gap arithmetic. Discrete group weak convergence, prime-group construction, uniform Riemann estimates and bounded spectral-calculus comparison are analytic arguments, not asserted full Lean verification.
