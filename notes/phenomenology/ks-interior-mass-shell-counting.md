[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original constant-length Schwarzschild interior: exact mass-shell classification, regular rigging and analytic large-mass counting law

Primary source: Zhang et al., *Loop quantum Schwarzschild interior and black hole remnant*, arXiv:2006.08313v4 (https://arxiv.org/pdf/2006.08313), Eqs.(8)–(12),(14)–(20), and their Fig.1 constant δ_b=√Δ example. Work with their selected ε_b=0, ordering b_b=0, positive orientation n≥0. The negative orientation is analogous. This packet is specifically for **constant positive δ_b**, not the mass-dependent scheme or alternative quantizations. It supplies an exact mass-shell mechanism and asymptotic linear counting, not individual adjacent-spacing convergence or black-hole evaporation physics.

## 1. Actual mass fibre and exact compact Birman–Schwinger reformulation

Set κ=γℓ_p²>0, l=L0γ>0, δ=δ_b>0 fixed, as in ks-interior-mass-gap-analytic.md. The actual source B=β_δ/δ has ket link κ(n+1)/(2i) from n to n+1 on the source's positive branch, with the conjugate backward link. The exact fibre is

    h(m)=h0+2ml B,
    h0=B²+γ²κ²δ² n².

The operators are self-adjoint with compact resolvent for fixed m, on the common domain described previously, and h0 has a strictly positive lower bound (explicit elementary bound in the preceding note). Their common form domain is D(n)=D(h0^(1/2)); B h0^(-1/2) is a bounded operator of norm ≤1 since ||Bf||²≤<f,h0 f> on the form domain. Also h0^(-1/2) is compact because h0 has compact resolvent and no zero spectrum.

Define on the positive orientation counting Hilbert space

    K=−h0^(-1/2) B h0^(-1/2).

This is a compact self-adjoint operator: B h0^(-1/2) is bounded, the other factor compact, and the expression is symmetric as a bounded form. The exact mass-dependent quadratic form becomes

    q_m(f)=<h0^(1/2)f, (I−2ml K)h0^(1/2)f>.

The map f↦h0^(1/2)f is a bijection from the form domain onto H because h0 has a gap. Thus the negative index of h(m) is exactly the negative index of I−2ml K, by transporting finite-dimensional negative subspaces. The kernel correspondence is also exact: if u is in ker(I−2ml K), f=h0^(-1/2)u obeys q_m(g,f)=0 against every form-domain g; the representation theorem then says f∈D(h(m)) and h(m)f=0. Conversely every such f gives a kernel u. Therefore the positive zero-shell masses of the *actual* source model are exactly

    m_j=1/(2l k_j),

where k_j ranges over the positive eigenvalues of the true compact K, with their multiplicities. In particular these roots are discrete, have no positive finite accumulation point and can only escape to infinity (if there are infinitely many). The number of shells strictly below m, counted with fibre multiplicity, is precisely N_−(h(m)).

This gives a rigorous discreteness result for the exact constant-length fibre rather than the source's informal expectation based on analytic eigenvalue branches. The analogous construction applies to n≤−1. Complex conjugation sends B→−B, so the negative mass shells are symmetric to the positive ones. We do not assert the two distinct n-orientation sectors have equal individual spectra; their large-mass counts have the same leading coefficient as shown below.

## 2. Every positive zero shell is a regular transversal crossing

This also resolves the derivative needed for genuine Dirac-delta group averaging at these roots. Let m*>0 be a zero shell. For any nonzero f in ker h(m*),

    0=<f,h0 f>+2m*l <f,Bf>,
    <f, ∂_m h(m*) f>=2l<f,Bf>=−<f,h0 f>/m*<0.

The restriction of ∂_m h to the entire finite-dimensional zero kernel is thus negative definite. The analytic form family h0+2ml B (B relatively form-bounded with arbitrarily small relative bound) admits locally analytic real eigenvalue branches through this finite kernel; their slopes are eigenvalues of the restricted derivative form, all strictly negative. No zero branch can persist on an interval, no shell tangency occurs, and all crossings change sign downward. Equivalently this follows from the exact inertia formula above. The statement is stronger than mere analytic dependence.

Use the source's mass spectral variable m for ξ_δc, with the δ(m,m') normalization used in (14)–(15), and locally diagonalize the fibre eigenvectors near a shell. For smooth compact mass test data supported away from other difficulties, the usual group-averaging distribution at h=0 gives

    ∫_R dt ∫ dm f̄_j(m) g_j(m) exp(it ω_j(m))
       = 2π Σ_(m*:ω_j(m*)=0)
               f̄_j(m*)g_j(m*) / |ω'_j(m*)|.

Every derivative weight is finite and strictly positive by the preceding calculation. Degenerate zero shells use the analytic branch basis diagonalizing the restricted derivative; summing their contributions gives a finite-dimensional shell quadratic form, and multiplicities must be retained. The standard regularized δ identity may be justified by a smooth approximate identity and the one-variable inverse-function theorem near each regular simple branch crossing. Since there are finitely many roots on a compact mass interval, no accumulation problem enters these local tests.

Thus the source's physical mass-shell Hilbert space is justified in this constant-length case as a weighted ℓ² of actual shell eigenvectors, unitarily equivalent to counting norm by rescaling their nonzero weights. The mass multiplication observable has precisely the root spectrum derived above. This does not say the source's bare counting normalization is identical to the unrescaled conventional group-averaging distribution; the derivative factors explain the needed spectral normalization, up to an overall constant and any corresponding normalization of the ξ spectral measure. It also does not infer a physical transition matrix element between shell masses from their count.

## 3. Five-diagonal exact large-mass Weyl counting law

We next extract the leading mass-shell counting coefficient without numerical extrapolation. Fix the positive constant δ and write a=γδ>0. At large positive m, use the scaled lattice coordinate x=n/m. The actual h(m)/m² is five-diagonal. Its leading symbol at fixed x is

    H(x,θ)=κ² x²(sin²θ+a²)−2lκ x sinθ,

using the Eq.(8) convention for the B carrier. A different row sign convention just sends θ↦−θ. To verify, the original B row on f_n=e^(iθn) has leading B/m eigen-symbol −κ x sinθ (the one-step n±1 differences are lower order at n=O(m)); B²/m² has the square symbol at leading order, as is seen directly by its next-neighbor and diagonal coefficients; the potential is γ²κ²δ² x². The coefficients of the finite-band normalized matrix differ from their leading polynomial coefficients uniformly by O(1/m) on every bounded interval of x.

The semiclassical law for the negative eigenvalue count here can be proved elementarily, avoiding any assumed continuum WDW momentum spectrum:

1. The exact completed square gives h(m)≥γ²κ²δ² n²−m²l². Choose constant R>l/(γκδ). The restriction to n>Rm has strictly positive quadratic form. Decoupling that tail from the finite block at n=floor(Rm) removes only finitely many matrix entries across a width-two interface, a finite rank self-adjoint perturbation of uniformly bounded rank. Thus the count of negative eigenvalues differs by at most a fixed number from the principal finite block count (variational codimension bound).

2. Split the finite block into consecutive blocks of length ℓ_m=floor(sqrt m), plus at most one shorter remainder. Erasing interblock links changes the negative count by O(m/ℓ_m)=o(m), by the same finite-rank variational estimate. On a block centered at scaled coordinate x_j, freeze every actual normalized diagonal and off-diagonal coefficient at its leading value there. The change has operator norm O(ℓ_m/m+1/m)=o(1) uniformly over all blocks: coefficients are polynomial in x on [0,R] and only five entries occur in a row. The min-max principle then bounds the block negative count between corresponding frozen counts below thresholds ±ε_m with ε_m→0.

3. Compare each constant five-diagonal open block with its periodic circulant version. At most finitely many entries across its two ends are changed, again altering spectral threshold counts by a uniformly bounded rank. The circulant eigenvalues are exactly H(x_j,2πk/ℓ_m) sampled at equally spaced angles. Summing counts over blocks and angles gives a two-dimensional Riemann sum with total normalization m and measure dx dθ/(2π). To pass moving thresholds ±ε_m, first sandwich by any fixed ±ε and then let ε↓0. The zero set of H on [0,R]×S¹ has measure zero (for x>0 the possible second root is a graph over θ; x=0 is a measure-zero line). Thus both bounds have the same limiting integral. The short remainder contributes at most ℓ_m=o(m).

This proves the exact leading eigenvalue-count limit

    lim_(m→∞) N_−(h(m))/m
       =(1/(2π))∫_0^∞∫_0^(2π) 1_{H(x,θ)<0} dθ dx.

The positive-space tail argument justifies the finite integral. It applies to the original compact-resolvent operator, not an approximation definition of the spectrum. The same leading calculation works for n≤−1 after reflecting n to −n−1; the offset in p_b² changes only the uniform lower-order coefficients.

## 4. Explicit coefficient and physical mass-shell asymptotic

For x>0, factor the symbol:

    H=κ x [κ x(sin²θ+a²)−2l sinθ].

The negative region requires sinθ>0 and

    0<x< [2l sinθ]/[κ(sin²θ+a²)].

Therefore for one orientation sector the exact count coefficient is

    C_δ = (l/(πκ))∫_0^π sinθ/(sin²θ+a²) dθ
        = [2l/(πκ sqrt(1+a²))]
            atanh[1/sqrt(1+a²)].

The integral uses y=cosθ, so the denominator becomes 1+a²−y² and y ranges from 1 to −1. This coefficient is finite and strictly positive for every fixed δ>0. In particular the compact Birman–Schwinger operator has infinitely many positive eigenvalues, since N_−(h(m))→∞.

By §1 the cumulative positive shell count in one orientation sector below m, counting genuine fibre multiplicity, is

    N_shell(m)=C_δ m+o(m).

Equivalently the ordered positive mass-shell sequence has

    m_j/j→1/C_δ.

For both orientation sectors included as the two source blocks the cumulative coefficient is 2C_δ; if physical mass-shell values are listed without multiplicities, possible exact coincident roots need separate degeneracy accounting. A gap-independent asymptotic *average* shell density is obtained; convergence of individual nearest-neighbor spacings is not asserted. The result explains the constant-length source's approximately linear Fig.1 shell plot analytically and provides an explicit coefficient retaining the fiducial length and Planck conventions of this particular model. It is not an estimate of a Hawking emission spacing for a specified state or interaction matrix element.

The mass-dependent δ_b(m)=√Δ/(2|m|) case does not obey this fixed-symbol semiclassical proof with a bounded rescaled x-range (the confining coefficient itself tends to zero). That is a distinct asymptotic problem, not a reason to extrapolate the formula to that scheme.

## Lean boundary

KSInteriorMassShellCounting.lean verifies exact finite symbol factorization, mass root and transversal derivative identities. Compact operator congruence, regular local group averaging and the finite-rank block Weyl law are analytic arguments, not a claim of full Lean verification or physical evaporation evolution.
