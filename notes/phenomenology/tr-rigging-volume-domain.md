[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What raw quadratic group averaging does to the physical volume domain

Fix c₀=√(12πG)>0, p the scalar momentum, k>0 the positive frequency variable, any extension β and γ>0 of the specified original mLQC-I 4n operator. The group-averaged constraint here is the **undressed** C=p²−c₀²k², taking its positive shell p=c₀k. This differs from inserting 2|p| or a half-density in the test before rigging. The linear comparison constraint is p−c₀k. Both are transported to the same physical Hilbert space L²(dk). The following result concerns which vector one actually prepares, not a different gravitational scattering theory.

## 1. Every regular finite-volume raw preparation misses every positive-moment form domain
Allow a finite superposition of genuine geometric volume sites with scalar momentum profiles h_n(p) smooth **up to p=0 from the right**, not necessarily analytic: Ψ=Σh_n(p)e_n. Suppose its positive raw quadratic rigging norm exists and the physical image is nonzero; compact support, rapid decrease or the separate finite-norm assumption handles the ultraviolet. Let Rₙ(k)=Nβ(k)Vₙ(k), where Vₙ is the real, even analytic row derived from the two Bessel orders and Nβ(k)>0 is the Stone factor on k>0. In the unit dk representation the two tests produce
```
 F_quad(k)= Nβ(k) H(k)/√(2c₀ k),     F_lin(k)=Nβ(k) H(k),
 H(k)=Σ h_n(c₀k)Vₙ(k).
```
The first denominator is the square root of the actual quadratic-shell Jacobian in the norm; the linear shell has none. H is C∞ at the right endpoint, complex-valued in general. For nonvertical β the quadratic integral is locally finite there because Nβ∼const·k. Vertically Nβ→√(2/π), so a smooth H must satisfy H(0)=0 for its raw norm to exist (otherwise there is the previous rank-one logarithmic divergence). This argument concerns the *remaining* well-normalized quadratic states, not a repeat of that divergence.

If any positive |ν|^a moment of such F_quad were finite at a clock τ, the [weighted-row theorem](tr-volume-domain-escape.md) would give an even analytic V(z) through k=0, nonzero identically, such that
```
 H(k)=√(2c₀ k) e^(−iτk) V(k),   k>0 sufficiently small.
```
Equality a.e. upgrades to pointwise by continuity on the open ray. A nonzero analytic even function at 0 has first order 2r for some r≥0 (if all jets vanish, it is identically zero on the strip, which would make F_quad zero). Hence the right side starts with b k^(2r+1/2), b≠0. This is incompatible with a smooth right-endpoint H, including an H flat there: a Taylor expansion through the next integer degree has no permissible leading half-integer. If H vanishes on a whole near-zero interval, analyticity likewise forces the physical state zero. Therefore **every such normalizable nonzero raw quadratic state, for every scalar clock, has infinite expectation of every positive original volume power**. Its probability distribution at finite sites still exists and it has unitary evolution. The same half power cannot be removed by a clock phase. No such conclusion holds for raw kinematic data nonsmooth at the shell vertex.

## 2. Such regular quadratic images are themselves norm-dense
Take any f∈C_c^∞(0,∞), away from threshold. The true first two geometric rows R₁,R₂ have no simultaneous zero on k>0 ([first-site matching](tr-first-volume-exact.md)). On their compact spectral support take real-row amplitudes
```
 h_i(c₀k)=√(2c₀ k) f(k) R_i(k)/(R₁(k)²+R₂(k)²),   i=1,2.
```
Extend by zero near k=0, on negative momentum and outside. These are smooth genuine two-site kinematic profiles and their quadratic image is exactly f. Therefore the raw regular image is a **dense linear subspace** in the unit dk norm, yet its intersection with every positive moment domain at every clock contains only zero. Norm approximation does not imply approximation in a geometric moment graph norm.

## 3. A dense finite-moment class really is linearly preparable with the same two physical sites
For the dense family from [the volume-form construction](tr-physical-volume-forms.md), at its chosen zero clock,
```
 F_P(k)/Nβ(k) = [cos²β+sinh²(wk)] e^(−t k²)P(k²),    w=π/2.
```
This identity follows from Nβ²=k tanh(wk)/[cos²β+sin²β tanh²(wk)]. Call the even entire right-hand side G. Choose
```
 h_i(c₀k)=G(k) V_i(k)/(V₁(k)²+V₂(k)²),   i=1,2 .
```
Here V₁,V₂ are *unnormalized*, so neither a threshold modulus nor division by Nβ(0) occurs. At the endpoint b₀=−2/d, λ=γ²/d², d=√(1+γ²), ℓ=asinh(1/γ),
```
 V₁(0)=b₀[−sinβ−cosβ·ℓ/w],  V₂(0)=√2 [λ V₁(0)−cosβ b₀/(d w)].
```
These two values cannot simultaneously vanish. At k>0 put A=sinβ/cosh(wk), B=cosβ/sinh(wk). The first-site cosine/sine quadrature and its second-site companion give exactly
```
 V₁²+(d/k)²[V₂/√2−λV₁]²=b₀²(A²+B²)>0.
```
Thus the denominator is positive through the whole real line by evenness. For |k|≥1 it is bounded below by a fixed multiple of exp(−2w|k|) and both rows with any fixed derivative are bounded by a fixed polynomial times exp(−w|k|); these follow directly by differentiating the elementary sine/hyperbolic row formulas. Every derivative of the reciprocal then grows at most exponentially times a polynomial, absorbed by the Gaussian. The resulting two h_i extend as smooth even Schwartz functions of the entire real p line. Their actual *linear* rigging image is F_P, including the finite list of volume-wall cancellations that made the class norm-dense at any fixed power. To move the preparation clock, multiply both scalar profiles by exp(−iτ p/c₀), preserving smoothness.

Applying the raw quadratic prescription to exactly these same regular h_i for nonzero P yields a different, normalizable state subject to the obstruction above: vertically G already vanishes as k² and nonvertically N vanishes linearly, with Gaussian ultraviolet decay in both cases. To produce the **same** positive physical state by quadratic rigging, multiply the scalar profiles on shell by √(2p) first. This keeps them square integrable and gives the correct norm, but generally removes smoothness at p=0. Conversely, the full all-state physical unitary dressing between dν=dk/(2c₀k) and dk remains valid, including its naturally transported unbounded volume form domains. This resolves why the different conclusions on ordinary tests do not signal physically inequivalent Hilbert spaces or a universal obstruction for all quadratic rigging inputs.

Analytic assumptions explicitly used: the original site/Stone transform, finite-moment strip continuation, and the standard coarea group-averaging prescription. Algebraic row identities and the square-root weight are separate from full claimed Lean verification.

**What was actually kernel-checked.** Squaring the hypothetical identity gives H²=2c₀ k B² with B=e^(−iτk)V a nonflat analytic germ. Normalized one-sided Taylor coefficients multiply by Cauchy convolution. If the first nonzero coefficient of B is m, the right side first appears in degree 2m+1. The stock Lean leaf proves this entire obstruction by induction without assuming H has a first nonzero jet: equality of the even coefficients through degree 2m successively forces H₀,…,H_m to vanish, after which degree 2m+1 forces 2c₀ B_m²=0, impossible. ThiemannRawRiggingGerm af6aa1d94bf0e48b88c729f1d7419bcde40b4e011f65b50d7e81bc6dbc65025a, only standard axioms. Actual half-density/coarea and the finite-volume strip theorem remain analytic bridges.

## 4. Sharp regularity: the C∞ obstruction is not a finite-differentiability prohibition
The k^{1/2} in the raw scalar test can be hidden at any *finite* derivative order without changing the desired volume moment threshold. More precisely, for **any** γ>0, β, and integers m,r≥0, there is a genuine unit positive state whose prepared-clock volume moments are finite **exactly** for 0<a<2r+1 and whose even spectral numerator V(k)=F(k)/Nβ(k) vanishes to **exactly** order 2m at zero. The two controls (physical threshold and de Sitter wall) can thus be prescribed independently. At all other clocks no positive power is finite. Such a good state may be produced by two smooth *linear* kinematic profiles. In raw quadratic preparation its required effective scalar germ is p^(2m+1/2) times a nonzero analytic factor: it admits a C^(2m,1/2) representative but no C^(2m+1) right-endpoint germ. This is an exact regularity statement, not a failure of finite detector resolution.

Set t>0, c=cosβ. Choose the real positive even analytic factor X(k)=c²+sinh²(wk) if c≠0, and X(k)=sinh²(wk)/k² with its removable value w² if c=0. Prepare
```
 F(k)=Nβ(k) X(k) k^(2m) e^(−t k²) P_r(k²).
```
There is no division by zero in a physical norm. For moment constraints push the positive measure Nβ² X k^(2m)e^(−t k²)dk to x=k². The weight Nβ² X is k sinh(wk)cosh(wk) in the nonvertical case and sinh(wk)cosh(wk)/k vertically; both are strictly positive with every polynomial moment finite. Choose the real polynomial P_r(x)=1+Σ_{j=1}^r a_j x^j so ∫x^h P_r(x)dμ=0 for h=0,…,r−1. These are uniquely soluble: the r×r coefficient matrix is the positive-definite real Gram of 1,x,…,x^(r−1) for x dμ. If the h=r moment also vanished, P_r would be orthogonal to itself, impossible because P_r(0)=1. Thus the first nonzero even wall derivative is **exactly** 2r, not merely at least 2r.

For the nonvertical case the true lattice generating kernel is a combination of polynomial-times-Gaussian transforms as before, flat at z=1. Vertically the division by k² gives instead the factor sinh(wk)/k in the full-line Gaussian transform: use sinh(wk)/k=(1/2)∫_{−w}^w e^(uk)du to see it is an integral of uniformly shifted Gaussians, still flat to arbitrary order as Re v→∞ on every bounded imaginary strip. The two wall derivatives are the same moments up to the already computed nonzero phases. The exact order 2r yields the leading conjugate pair n^(−r−1)e^(±inθ); harmonic summation of their squared modulus gives the sharp cutoff, including logarithmic divergence at a=2r+1. At threshold V=X k^(2m)e^(−t k²)P_r has exactly the assigned zero because X(0)>0. Multiplying the earlier two smooth linear kinematic profiles by √(2|p|) produces the quadratic input of the claimed differentiability. At least one of these two raw profiles has a nonzero leading half-integer term by the noncoincident endpoint row identity. Conversely no finite superposition of all C^(2m+1) raw scalar profiles can realize this state: their combined H would be that regular, in contradiction to its necessary right-hand cusp.

**Simple usable example.** For any nonvertical β, m=0, r=1, write μ₀(t)=∫₀∞ k sinh(wk)cosh(wk)e^(−t k²)dk=(√π w)/(4t^(3/2)) exp(w²/t). Its next x moment is −μ₀′, so
```
 P₁(x)=1−[2t²/(3t+2w²)]x
```
does the job for every γ. The resulting state has finite mean and variance but divergent cubic moment at the chosen clock, even without tuning β or γ. It needs a genuine √p leading cusp if made with the raw quadratic constraint.

**Scalar-time return as an independent physical consequence.** Let ρ=|F|² after normalization. It is an even analytic threshold density on the positive side, rapidly decreasing with all needed derivatives. Given the specified order m,
```
 ρ(k)∼b k^d,     d=4m (vertical),    d=4m+2 (nonvertical),   b>0 .
```
The actual return amplitude ∫ρ(k)e^(iτk)dk is i^(d+1)d! b τ^(−d−1)+O(τ^(−d−2)) at positive late τ by repeated integration by parts. The return probability has therefore exponent 8m+2 vertically and 8m+6 nonvertically, entirely independent of the freely specified moment cutoff 2r+1. This compares a bounded relational interference/readout with the unbounded geometric moment of the *same* physical preparation.
