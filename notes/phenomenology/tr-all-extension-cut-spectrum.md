[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Every original separated extension: a scalar spectral cut, essential angles, and a completely mismatched state

Fix the same original 4n tape and compare self-adjoint gravitational realizations of [Assanioussi et al., arXiv:1906.05315v1](https://arxiv.org/pdf/1906.05315v1). The negative tower begins at a, the representative of 1+2β/π mod 2 in (0,2]; order 0 is never a normalizable state. Denote the actual positive gravitational projection by P_a(γ). For every a separately it is a decreasing scalar multiplicity-one family of cuts across γ>0. For every two a,b and the same γ:
```
 σ_ess(P_a−P_b)=[−κ,κ],   κ=|sin(π(a−b)/2)|=|sin(β_a−β_b)|.
 For 0<a<b≤2:   dim(ran P_b ∩ ker P_a)=1 if b−a>1, zero otherwise;
                 dim(ran P_a ∩ ker P_b)=0.
```
When the one dimension exists we construct its actual original tape below. At b−a=1 perfect discrimination can be approached but not actually attained by a normalizable state. These are comparisons of **realizations on one common original volume tape** and signs of their gravitational generator, not a claim about all positive matter-density spectra, changes of γ in physical time, or all discrete intermediate angular outliers. In particular the arbitrary-a matter-density negative count has not been inferred from this.

## Actual sign projection becomes an ordinary cutoff in a calibrated Hilbert space

Use the analytic Dirichlet original tape h(z)=Σ f_n zⁿ/√n anchored at z=0. Set w=(1+z)/(1−z), ℓ=logγ, u=arsinh(w/γ), v=e^(−u). The conformal image of Re w>0 is Re v>0, |v|<1. The original normalized negative modes of order ν=a+2j have exactly the analytic raw tapes
```
 e_ν(z)=√(2/ν)·[v(z)^ν−v(0)^ν] .
```
Indeed u=i x on the inner arc and u=Z+iπ/2 on the adjacent outer one. The actual mode's cosine trace there is proportional respectively to cos(νx) and cos(πν/2)exp(−νZ); reflection gives the other half. For these normalized powers the right-half-disk area Dirichlet form gives norm one; distinct orders in the same tower are orthogonal by a half-circle phase integral. Completeness of the negative tower is already proved in the [original mixed transform](tr-mixed-plancherel.md); the bare phase trace is not used to infer completeness on its own.

Write R_a=I−P_a. Its reproducing kernel is the doubly anchored series obtained from Σ_j (2/ν)(v(z)conj v(w′))^ν (subtract the values at z=0 and w′=0, restore their common value). Differentiating at every finite ℓ is locally absolutely convergent. Since ∂ℓ v^ν=ν v^ν(1−v²)/(1+v²), the complete geometric sum gives exactly
```
 ∂ℓ K_a^−(z,w′) = ψ_(a,ℓ)(z) conj ψ_(a,ℓ)(w′),
 ψ_(a,ℓ)(z)=F_a(w e^(−ℓ))−F_a(e^(−ℓ)),
 F_a(p)=exp[(1−a)arsinh p]/√(1+p²).
```
Each unanchored factor is 2v^a/(1+v²). This is a weak rank-one projection-measure density, not a normalized scale-by-scale state. Kernel positivity shows exactly nested negative projections, without any adiabatic approximation. At ℓ→−∞ the reproducing kernel goes to zero. At ℓ→+∞ the unanchored sum at s=v(z)conj v(w′) is −log(1−s²)+c_a+o(1), by comparison of its coefficients with 1/(j+1). For w,w′ fixed in the right half-plane 1−s²∼2(w+conj w′)/γ, giving after the four-term subtraction the full disk kernel −log(1−z conj w′_disk). These weak limits on reproducing vectors are strong limits of nested projections.

It follows that the map U_a from reproducing tests to the scalar functions ψ_(a,ℓ) (with pairing conjugated consistently) extends isometrically to L²(dℓ), with R_a(γ)=U_a*1_(ℓ<logγ)U_a. It is **onto**: the orthogonal projection R_a implies that the isometric range is invariant under every half-line indicator, by comparison of the compression norm and that of the cut itself. Thus the range reduces the scalar multiplication algebra and equals L²(E) for some E. For every real ℓ at least one of a countable dense set of z-tests has ψ_(a,ℓ)(z)≠0 (F_a is not constant); hence E has full measure. Real coefficients suffice first, complex linearity provides the full unitary. The [two endpoint Jacobi polynomial maps](tr-original-extension-projectors.md) give independent simpler realizations at β=0,π/2.

## The full inter-extension phase, and its endpoint jump

Use the Fourier convention exp(−iωℓ). For 0<Re s<a,
```
 ∫_0^∞ p^(s−1)F_a(p)dp
 = ∫_0^∞ (sinh u)^(s−1)e^((1−a)u)du
 = 2^(−s) Γ(s) Γ((a−s)/2)/Γ((a+s)/2).
```
Substitute exp(−2u) in the second integral. In the anchored difference the factor w^(−s)−1 removes the pole at s=0, so the Fourier boundary s=iω is justified by integrable anchored tails. First use real w>0; these reproducing tests are total by analyticity. Therefore U_a U_b* is the actual unitary Fourier multiplier
```
 m_ab(ω)= Γ((a−iω)/2) Γ((b+iω)/2) /
          [Γ((a+iω)/2) Γ((b−iω)/2)] .
```
The sign corresponds to the displayed Fourier convention. The modulus is one. Its limits at ω→±∞ are exp[∓iπ(a−b)/2]; their separation has modulus 2κ. The common cutoff ℓ=logγ can be translated to 0 because Fourier multipliers commute with translations.

For clarity about the **essential spectrum**, put P=1_(ℓ>0), Q=m P m* in one scale representation. In Fourier-multiplier notation m is the convolution operator. Its two off-diagonal blocks between the complementary ℓ half-lines, after reflection, are Hankel kernels check(m)(±(s+t)), s,t>0. Differentiated Stirling estimates give m′=O((1+|ω|)⁻²), m″ integrable. Off zero, inverse Fourier transformation by parts gives check(m)(v)=c/v+O(log(2/|v|)) near 0, |c|=κ/π; check(m)=O(v⁻²) at infinity. Indeed the error in the transform of m′ at the origin is controlled by ∫|m′(ω)|min(2,|ωv|)dω=O(|v|log(2/|v|)). The contact delta term never enters an off-diagonal half-line block. Subtract the appropriate complex multiple of 1_(s,t<1)/(s+t): the remainder is Hilbert–Schmidt by integrating the squared bounds against v dv.

The positive truncated Carleman operator on (0,1) becomes, under logarithmic coordinate and its norm Jacobian, the half-line compression of convolution with 1/[2cosh((x−y)/2)]. Its multiplier π sech(πω) gives the bound [0,π]; long normalized windowed plane waves translated far from the finite endpoint give Weyl sequences for every value in that interval. Consequently each off-diagonal block has essential singular values [0,κ]. (P−Q)² has the two products of those blocks with their adjoints as its diagonal blocks relative to P, so its essential spectrum is [0,κ²]. The anticommuting operator L=P+Q−I satisfies L²=I−(P−Q)² and is uniformly invertible away from |λ|=1 on the corresponding squared spectral window. It sends Weyl sequences to the reflected ones; taking closed limits also handles κ=1. This proves the asserted full essential interval without excluding possible discrete outliers in the open gap between κ and 1.

## Exact complete discrimination, including the critical endpoint

Let 0<a<b≤2 and d=(b−a)/2∈(0,1). Factor m=h_+/h_− with h_±(ω)=Γ((a∓iω)/2)/Γ((b∓iω)/2), nonzero holomorphic in the corresponding upper/lower half-planes. Their moduli on the real axis are asymptotic to (|ω|/2)^(−d). Let
```
 q(t) = 2 e^(−at)(1−e^(−2t))^(d−1)/Γ(d),  t>0;   q=0 for t<0.
```
The ordinary beta integral gives its Fourier transform h_−; the reflected q(−t) has transform h_+. q∈L² iff b−a>1, its squared norm being 2B(a,2d−1)/Γ(d)². In that case set U_b f(ℓ)=q(ℓ−logγ)/‖q‖: then U_a f(ℓ)=q(logγ−ℓ)/‖q‖. This *same normalizable original* f is positive in b, negative in a, with exact probability one in each statement. When d=1/2 the local norm diverges logarithmically; no threshold vector is silently retained.

Uniqueness and impossibility in the other direction: if Fourier transforms f_b,f_a of two such half-line-supported scale waves obey f_a=m f_b, then f_a/h_+=f_b/h_−. The left is the boundary of an upper-half-plane Hardy function times an analytic function of polynomial growth; the right has the lower-half-plane counterpart. Their common inverse Fourier transform is a tempered distribution supported at 0. To justify support after division, multiply each side in its own half-plane by (1∓iω)^(−N) with N large. The gamma ratio divided by that factor's inverse is bounded there (uniform right-half-plane Stirling outside a compact set); the Hardy half-line support is then standard Plancherel/Paley–Wiener. Undoing the regularizer by differentiation cannot enlarge support. Thus the common quotient is a polynomial in ω. L² on the real axis permits only a constant when d>1/2, and no polynomial when d≤1/2 because d<1. Reversing the support choices uses 1/h_± instead of h_±, whose real-axis growth already excludes even a nonzero constant. This proves the exact multiplicities quoted at the start.

## A second construction of that one dimension directly on the physical volume disk

The normalized wave above is not just an abstract projection theorem. In original tape coordinates its analytic generator is proportional, after subtracting its value at z=0, to
```
 v(z)^a · ₂F₁(a,1−d; a+d; −v(z)²).
```
Let A_j=(a)_j(1−d)_j/[(a+d)_j j!]. The coefficients of the actual a-tower powers are (−1)^j A_j and A_j∼const·j^(−2d). The half-disk norm Σ(a+2j)A_j²/2 is finite exactly for d>1/2, independent of the scale-coordinate proof. Its pairing with each b-tower power reduces by a polar area integral to a nonzero common factor times Σ_j (a+2j)A_j/[(a+2j)²−(b+2k)²]. This latter sum vanishes **exactly for every k**. For |Re s|<a write a product of beta integrals for
```
 Γ((a+s)/2)Γ((a−s)/2) / [Γ((b+s)/2)Γ((b−s)/2)]
  = 4Γ(a)/[Γ(a+d)Γ(d)] · Σ_j (a+2j)A_j/[(a+2j)²−s²].
```
Indeed splitting the two unit integrations into x<y and y<x, substitute x=uy or y=ux; the inner integral is B(a,d)₂F₁(a,1−d;a+d;u). Expand it and integrate each power of u. The series is normally convergent away from its poles since each tail term is O(j^(−1−2d)). Meromorphic continuation and evaluation at s=b+2k give zero from the reciprocal gamma pole. This proves direct annihilation of the *entire* opposite negative tower, not a finite truncation.

**Verification scope.** Native stock Lean 4.37.1 ThiemannAllExtensionSpectralCut f4588500ea53 verifies the exact geometric derivative factor, complex phase moduli, two-pole contraction, hypergeometric coefficient step/positivity, and equivalence of both sharp normalizability criteria. The conformal source realization, onto Mellin cut transform, essential-spectrum and half-line support analysis are analytic. No claim of a kernel-checked continuum theorem or a disproof of the entire source paper.
