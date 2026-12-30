[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Finite-volume localization in the actual positive-frequency mLQC-I Hilbert space

Use the [unitary 4n Laguerre–Bessel construction](tr-laguerre-liouville.md), rechecked against the original densitized coefficients. Positive projection Π⁺ is not the identity on the geometric kinematic tape. Below eₙ is the normalized symmetric label |ν|=4n, d²=1+γ², λ=γ²/d², ℓ=arsinh(1/γ), r=e^(−4ℓ), and the negative radial orders are κⱼ=κ₀+2j, κ₀∈(0,2].

## Strict leakage for every finite detector, even without band limitation

For every nonzero finite tape g, its raw overlap with J_ν is b_g(ν)=−2e^(−νℓ)P_g(ν)/d for a nonzero polynomial P_g. Coefficients are those of the Laguerre transform; the n-th label contributes degree n−1 with leading (−2/d)^(n−1)/[√n (n−1)!]. The polynomial cannot vanish on the whole infinite negative tower, so Π⁻g≠0. Nor can Π⁺g=0: for a real g, its positive spectral overlap is proportional to Re[T(k)P_g(ik)e^(−ikℓ)]/|T(k)|. Dividing by the highest power of k, one gets at large k a nonzero cosine quadrature along an appropriate sequence whose phase tends to a constant after removing the kℓ term. All factors are continuous and ℓ>0, hence the positive spectral density cannot vanish a.e. A complex tape follows by separating real and imaginary parts in the real standing-wave basis.

Consequently every compression P_D Π⁺ P_D to *any finite set D of genuine volume labels* has every eigenvalue strictly between 0 and 1. For every normalized positive physical state at every clock,
```
  Pr{n in D} ≤ λ_max(P_D Π⁺ P_D) < 1 .
```
This uniform upper bound is sharp and is attained by normalizing Π⁺v for a top eigenvector v of the compression. In particular **no nonzero finite-volume tape at even one clock is a positive-frequency physical state**, regardless of its spectral bandwidth. For γ=1, D={4,8} (labels), the sharp bound is (13+3√17)/32 horizontally and (19+3√17)/32 vertically; the individual single-site bounds are 1/4 and 3/4 for D={4}. These are worst cases, not outcomes asserted for arbitrary prepared states. This is stronger than the elementary per-state assertion that a Fourier function usually has noncompact support.

A general explicit tail bound uses the first N consecutive labels. Let B be their overlaps with the first N normalized bound modes. Then I−P_N Π⁺P_N ≥ B*B and all eigenvalues of this compression are ≤1, hence
```
 Pr{n>N} ≥ det(B*B)
         = (4/d)^[N(N−1)]/N! · Π_{j=0}^{N−1} (8κⱼ e^(−2ℓκⱼ)/d²)>0.
```
The identity is the Vandermonde determinant of the polynomials P₁,…,P_N on the actual distinct equally spaced κⱼ, including all normalization factors. For a nonconsecutive detector contained in {1,…,N} the same bound applies. This simple lower bound need not be optimal.

## Vertical extension: exact all-N compressed negative determinant

Here κⱼ=2(j+1). The negative spectral Gram on the first N labels is a polynomial Gram in j with weight (16r/d²)(j+1)r^j and leading coefficient (−4/d)^m/[√(m+1)m!] in degree m (the label is m+1). The requisite monic norms can be obtained directly, without assuming a named orthogonal-polynomial identity. For |z| small take
```
 F(j,z)=(1−z/r)^j (1−z)^(−j−2).
 Σ_{j≥0}(j+1)r^j F(j,z)F(j,w)=(1−r)^(-2)(1−zw/r)^(-2).
```
The latter follows from ∑(j+1)u^j=(1−u)⁻² in a common neighborhood of zero. The z^m coefficient of F is a polynomial in j of degree m with leading (1−1/r)^m/m! (expand its log or use the finite binomial rule). Its squared norm is (m+1)r^(−m)/(1−r)² and different degrees are orthogonal. Thus the monic squared norm is (m+1)(m!)²r^m/(1−r)^(2m+2). Gram–Schmidt, including the true geometric normalization factor and the leading physical coefficients, now gives exactly
```
 det(P_N Π⁻ P_N) = Π_{m=0}^{N−1} (16r/[d²(1−r)²])^(m+1)
                   = λ^[N(N+1)].
```
The final equality uses sinh(2ℓ)=2d/γ². In particular **every positive physical state has Pr{|ν|>4N} ≥ [γ²/(1+γ²)]^[N(N+1)]** in the vertical extension; this strengthened bound keeps all negative modes and specializes to the *exact* one-site compulsory leakage at N=1. At γ=1 and N=2 the determinant is 1/64, while the exact optimal compulsory tail is (13−3√17)/32≈0.0197. No assertion that the determinant equals the smallest eigenvalue at N>1.

**Closed determinant also at arbitrary β.** Set α=κ₀/2∈(0,1]. The new weight is (16r^α/d²)(j+α)r^j. For the *unmodified* geometric weight r^j use F₁(j,z)=(1−z/r)^j/(1−z)^(j+1); its two-variable Gram is (1−r)^(-1)(1−zw/r)^(-1). Thus the monic polynomial p_N has leading rescaling N!(r/(r−1))^N times [z^N]F₁, with monic squared norms (m!)²r^m/(1−r)^(2m+1). Multiplying the weight by (j+α) multiplies its N-dimensional Hankel determinant by (−1)^N p_N(−α). One quick proof is the usual determinant formula for p_N (adjoin the evaluation row 1,x,…,x^N to the N moment rows). Evaluate at x=−α, then add α times each preceding column (from right to left); expanding the resulting last row leaves exactly the determinant with moments μ_{j+1}+αμ_j. This proves the finite identity directly. Including the same genuine lattice coefficient factors gives the all-extension formula
```
 det(P_N Π⁻ P_N)
   = r^(αN) λ^[N(N+1)] [z^N](1−z/r)^(-α)(1−z)^(α−1).
```
The coefficient is strictly positive. At α=1 it is r^(−N) and recovers the vertical formula. This determinant, not a count of modes, gives a certified lower bound to the probability outside the first N volumes for every physical state, including energy-unbounded ones.
