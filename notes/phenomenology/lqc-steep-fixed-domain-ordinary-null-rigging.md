[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true fixed-domain ordinary uncalibrated rigging in the steep original LQC null sector

For a>c (the steep negative-exponential source) there is now a fixed real self-adjoint realization of the full original coupled LQC difference constraint, with real compact-clock sources and genuinely convergent ordinary raw zero-energy sharp, Gaussian and Abel group averages. The limit is explicit and positive on an infinite-dimensional space of null preparations, with no phase randomization, no logarithmic smoothing, no energy-dependent Gram division and no subsequence. It contrasts with the shallow fixed-domain dilation sector's actual log oscillation. This is not merely the previously constructed auxiliary free escape-cone projection: the sources lie on one fixed compact scalar interval of the original model, and convergence of the *scaled true operator with its chosen boundary sector* supplies their absolute raw spectral measure.

## 1. Real dense null profiles admitted by the true steep-wave construction

Use the genuine [steep scalar-null wave theorem](lqc-negative-exponential-steep-null-abel-response.md). With y=log n+cφ, each fixed compact smooth profile F satisfying finitely many linear moment conditions has an actual true homogeneous solution U_F such that

    ||U_F(φ)−F(log n+cφ)||_K →0,
    ||U_F'(φ)−c F'(log n+cφ)||_K →0,       φ→−∞.

Both original norms are bounded there, the solution is strict at finite scalar clocks, and its right scalar tail is auxiliary-square-integrable. The original Wronskian across any clock is W(U_F,U_G)=2c∫ F G' dy for real data. We use that theorem at one fixed sufficiently high exponential Taylor order, with all its finitely many constraints, not a freely assumed plane wave on the whole lattice.

Its compact admissible profile subspace is dense in the even and odd parts of H^m(ℝ) for every fixed integer m≥1, after separately intersecting with the desired parity. To see this, the finite moment conditions can be expressed as finitely many exponential-polynomial moments of the *initial profile F*. The earlier transport recursion has (∂_y+r/(2c))F_r=Y_r/(2cr) with Y_r a combination of exponential-weighted derivatives of earlier compact F_p. Testing against any exponential polynomial Q(y), solve (−∂_y+r/(2c))P=Q within exponential polynomials (nonresonant exponents solve a triangular polynomial system; at resonance integrate the polynomial). Integration by parts then expresses the moment of F_r in terms of moments of earlier profiles and thence of F. This works inductively once the earlier compactness conditions hold. Taking the resulting finite list of linear exponential-polynomial functionals on F ensures exactly the corresponding recursion is compact at every step. All exponents are real, so no oscillatory Fourier evaluation convention is involved.

Annihilation of this finite-kernel subspace on compact smooth even (respectively odd) tests implies a functional is a finite linear combination of the restricted moment functionals, by elementary finite-dimensional range factorization. Their even or odd parts are again exponential polynomials with real exponents. No nonzero such polynomial defines a bounded functional on global H^m: if a real exponent or nonconstant polynomial dominates at one end, translating a suitably chosen smooth bump to that end gives unbounded functional but fixed Sobolev norm (symmetrize or antisymmetrize the translates for the desired parity). A remaining nonzero constant is also unbounded: sum N mutually disjoint translates of a fixed bump and its parity reflection, normalized by √N; integer derivative Sobolev norm is bounded while the constant moment grows as √N. Thus the continuous annihilator in each parity Sobolev subspace is zero, proving density by Hahn–Banach. This proof does not discard any finite compactness condition required by the true wave theorem. Denote the resulting real compact admissible spaces by D_even and D_odd and complexify linearly when needed.

Fix a common real scalar cutoff ζ turning on the right tail at an arbitrary finite scalar interval. For every F∈D_even the actual cutoff ζ U_F is in the maximal graph. Their pairwise Wronskians vanish because F G' is odd, so adjoining all of these to the closed minimum graph gives a symmetric conjugation-invariant domain. Its closure has equal deficiency indices and admits a real self-adjoint extension A. Choose **one** such A and keep it fixed. No uniqueness of the unspecified rough boundary realization is needed. The real odd profiles G∈D_odd define our fixed compact-clock sources k_G=C*(ζ U_G). The prior strict propagation gives ordinary support in the common transition interval, including the full countable volume tail. We will compute their actual full-line spectral measure near zero, for every fixed finite combination, in this same A.

## 2. The scaling limit of the true operator, with the actual chosen boundary

Let r>0 be small, introduce ξ=−rφ≥0 for the scalar past and keep y=log n+cφ. On the comparison space L²((0,∞)_ξ×ℝ_y) use

    L=2c ∂ξ∂y.

Its self-adjoint realization below has even boundary profile at ξ=0. Fourier transform y with convention e^(−iky), parallel Lebesgue normalization (2π)^−1/2. For k>0 unfold the positive and negative spatial frequencies using a coordinate s∈ℝ:

    s= ξ/(2ck) for +k,    s=−ξ/(2ck) for −k,
    (Wf)(s,k)=√(2ck) f̂(ξ, ±k).

This is an exact isometry onto L²(ℝ_s×(0,∞)_k), since dξ=2ck |ds|, and L becomes i∂s on its standard self-adjoint Sobolev domain in s. Continuity at s=0 is exactly equality of the +k and −k boundary values, i.e. the even profile condition. For energy spectral transform in s use e^(+iEs), so i∂s becomes multiplication by E. No claim that this L alone is the original operator is made; it is the comparison whose graph relation to A is now proved.

For bounded identification of the comparison Hilbert space with the original auxiliary space use mesh cells [log n,log(n+1)) of length Δ_n and set, for φ<0,

    (J_r f)_n(φ)=√(r n/Δ_n) ∫_{log n}^{log(n+1)}
                                      f(−rφ,x+cφ) dx,

zero for φ≥0. Cauchy–Schwarz with the original 1/n norm and dξ=−r dφ makes J_r a contraction. For smooth compact profiles it becomes an isometry in the r→0 limit: on ξ≥δ>0 the volume n grows exponentially in 1/r, so the log-mesh quadrature error tends to zero; the ξ<δ part has arbitrarily small norm by first taking δ↓0. The physical x=log n≥0 lower cutoff disappears there, retaining precisely the original positive-volume endpoint rather than inventing negative volumes. Direct sampling √r f(−rφ,log n+cφ) differs from J_r f in norm by o(1) on such profiles. Extend asymptotic isometry to all inputs by density and contraction.

An effective graph core is generated by smooth compact interior functions of (ξ,y), away from ξ=0, and χ(ξ)F(y), where χ is any smooth compact scalar cutoff equal to one near ξ=0 and F∈complexified D_even. To justify graph density first unfold to i∂s and take smooth compact s, smooth k compactly supported away from k=0; these are a core by the product Hilbert norm. Pull back, giving smooth ξ with compact support and Schwartz y with smooth even boundary trace. Approximate that trace in H¹(y) by admissible compact even profiles using the density just proved. The graph norm of χ times the boundary difference is bounded by its H¹ norm since Lχ F=2cχ' F'. The remaining core input with zero boundary can be cut off at ξ=δ: its smooth remainder and its first y derivative vanish at ξ=0, so ∂ξ cutoff costs O(ξ/δ) in an interval of length O(δ), tending to zero in L². Cut off Schwartz tails in y as well with their controlled first derivatives. This proves the proposed graph core, independent of any abstract boundary completion of A.

For an interior compact input f take its direct sample. It belongs to the common true finite-volume compact-smooth-scalar core for each fixed r. On its support the original potential is q exp(2(a−c)φ+2y), exponentially small in 1/r since ξ is bounded below and y bounded. The [original logarithmic stencil expansion](lqc-negative-exponential-rigging-escape-cone.md) controls D_lat−∂_x² likewise exponentially after division by r. The exact derivative cancellation is

    [−(−r∂ξ+c∂y)²+c²∂y²]/r
          = 2c∂ξ∂y−r∂ξ².

Thus the sampled vectors approximate J_r f and their actual A/r actions approximate J_r Lf, in genuine auxiliary norm.

For the boundary core function f=χ(ξ)F(y), use instead the actual zero wave √r χ(−rφ)U_F(φ), extending χ identically one to negative ξ. This vector belongs to Dom A: its difference from √r ζ U_F is compact in scalar time with true strict Cauchy control, hence in the minimum graph by the original volume cutoff/derivative argument. In the far past it is compact in ξ; in the right scalar tail its norm is O(√r) because U_F is square-integrable there. On ξ>0 the strong true asymptotic of U_F, dominated by the uniform K norm, gives convergence to J_r f after the time rescaling. Its exact true A/r action is

    √r [2χ'(−rφ)U_F'(φ)−rχ''(−rφ)U_F(φ)],

and converges to J_r(2cχ' F')=J_r Lf, again by the true derivative asymptotic (the cutoff derivatives vanish near ξ=0). Therefore for every effective graph-core vector f there are original domain vectors f_r with

    ||f_r−J_r f||→0,       ||(A/r)f_r−J_r Lf||→0.

The ordinary nonreal resolvent identity and its uniform bound now give strong generalized resolvent convergence
||[(A/r)−z]⁻¹J_r g−J_r(L−z)⁻¹g||→0 on the dense set g=(L−z)f and hence on all g. Products of resolvents then give the same intertwining for every bounded continuous filter vanishing at infinity by Stone–Weierstrass and the uniformly contractive functional calculus. This is the scaled true A with its chosen boundary sector; only the graph limit was free and we have retained its correct even boundary using actual domain waves. It makes no assertion of completeness of the asymptotic channel across other domains.

## 3. Absolute zero spectral measure of the same fixed compact-clock odd sources

For real or complex G∈D_odd consider k=k_G as above. Let χ be the same scalar cutoff near ξ=0 and set W_r=(ζ−χ(−rφ))U_G. This is a true compact-clock strict vector in Dom C_min even though ζ U_G alone need not satisfy the chosen A domain. Its exact graph equation is

    A W_r = k − F_r,
    F_r=2rχ'(−rφ)U_G'−r²χ''(−rφ)U_G.

Thus with f₀(ξ,y)=χ(ξ)G(y), g=2cχ' G', the actual asymptotic estimates give

    √r W_r → −J_r f₀,
    r^−1/2 F_r → J_r g

(in the sense that their norm differences tend to zero). Here f₀ is deliberately *not* in the even-boundary graph of L. For any smooth compact energy filter b with also Eb bounded and continuous, apply the exact identity r^−1/2 k=(A/r)√r W_r+r^−1/2F_r and the two bounded functional-calculus convergence results. It follows that

    r^−1/2 b(A/r)k   is strongly approximated by
       J_r [ b(L)g−(L b(L)) f₀ ].

This uses only the bounded product Lb(L), never applying the effective self-adjoint derivative to its inadmissible f₀. Unfold into s and k>0. W f₀ has right value √(2ck) Ĝ(k) and left value √(2ck) Ĝ(−k)=−√(2ck) Ĝ(k) at s=0. On either open half-line, the genuine vector Wg is its bulk i∂s derivative. Distributionally i∂s W f₀= Wg + i [2√(2ck) Ĝ(k)]δ(s), the standard derivative jump law. Fourier transforming the full real s line shows the above bounded difference equals

    − (i/√(2π)) b(E) 2√(2ck) Ĝ(k),      k>0

in the effective energy representation. The expression is in L² for the bounded compact energy filter and the actual admissible smooth G. By asymptotic isometry of J_r this yields the exact uncalibrated positive spectral limit

    lim_(r↓0) r^−1 ||b(A/r)k_G||²
          = [ (4c/π)∫₀∞ k |Ĝ(k)|² dk ] ∫ℝ |b(E)|² dE.

The normalization includes both real temporal directions unfolded across the *one actual boundary*, not independent volume copies. Polarization gives the corresponding source cross-Gram; positive compact test functions follow by approximating square roots by smooth compact filters (local mass bounds follow first by choosing a smooth b equal to one on the desired compact set). Hence the actual signed spectral measures of these fixed compact-clock sources have a true full-sequence tangent equal to Lebesgue on the entire signed constraint-energy line, with complex cross-density

    γ(G,H)=(4c/π)∫₀∞ k conjugate(Ĝ(k)) Ĥ(k) dk.

Both signs are present symmetrically in this particular actual fixed-domain channel. This is not the bare spectral density of an arbitrary full-line source: these probes are the genuine compact-scalar cutoff currents of actual odd null profiles.

The earlier steep actual source bound gives μ_{k_G}([-s,s])≤C_G s for every chosen G and all extensions (its past norms and derivative are bounded). Dyadic tails then allow the ordinary sharp, normalized Gaussian and Abel averages, including complex cross-pairs by polarization. All three converge **without any rescaling beyond the standard delta normalization** to γ(G,H). In particular sharp normalization 1/(2r) on [-r,r] gives exactly γ; zero is not inferred from an auxiliary point eigenprojection. This is a genuine raw fixed-domain two-sided zero rigging, unlike the previous steep escape-cone result that first restricted auxiliary Fourier data to a comparison reducing wedge. No ensemble variation is used here.

## 4. Positive physical completion and scope

For real odd G, γ equals the positive half-derivative flux form; after complexifying odd profiles its norm is proportional to ∫ℝ |k| |Ĝ(k)|² dk. The integral is strictly positive for every nonzero compact odd profile. The admissible odd profiles are H¹-dense in the odd space as above, and the odd Schwartz profiles with Fourier compact away from k=0 are dense in this homogeneous half-derivative norm. Hence the physical completion is exactly the L²((0,∞),k dk) flux-function space through the displayed Fourier label, up to its constant 4c/π. It is a full continuous-label infinite-dimensional sector, not a list of separately chosen null packet probabilities. The ordinary rigging extends to a dense invariant preparation domain by adding true smooth range-of-A vectors and smoothing the k_G as in the earlier rigging argument: range contributions vanish in each standard regulator, absence of a zero atom ensures density, and positivity controls mixed terms. No phase of the fixed reference domain changes across the measurements.

This constructs a physically intelligible even-null reference reflection for which ordinary uncalibrated zero rigging really exists on its actual compact-clock null probes. It does not assert this is the unique physically preferred global reflection, that every steep compact-clock source has a density at zero, or that the critical a=c asymptotic is covered (the actual exponential smallness of q exp(2(a−c)φ+2y) in the scaled interior is essential). In the shallow sector the true past dilation modes instead give the log-periodic fixed-domain behavior already proved. The two mechanisms are distinct properties of the same original coupled difference ordering and canonical exponential source.

Lean 4.37.1 LQCExponentialSteepFixedDomainRawRigging.lean verifies the exact null principal cancellation, exponential-polynomial transport moment, unfolded even/odd boundary-jump coefficients and source decomposition. The actual graph convergence, physical source spectral limit and Hilbert rigging are analytic.
