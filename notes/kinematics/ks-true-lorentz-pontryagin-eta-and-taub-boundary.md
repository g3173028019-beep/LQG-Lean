[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Lorentzian gravitational Pontryagin charge, intrinsic η, and the missing actual Taub boundary shear

The real Ashtekar–Barbero Chern–Simons integral is not the four-dimensional gravitational Pontryagin primitive. On a smooth biaxial closed slice one can identify the exact discrepancy and reconstruct the **true Lorentzian** primitive from real geometric/holonomy data. On the same actual vacuum slab on which the Weyl modes cross up and back, the non-product endpoint correction is essential: omitting it would give 95/6 instead of the integer zero. The associated one-particle index remains perfectly well-defined even though the full naive Fock lift does not exist.

## Derivation from the actual vector Lorentz connection

Use positive coframe e¹=aσ₁,e²=aσ₂,e³=cσ₃; dσ₁=−σ₂∧σ₃ cyclic, ∫_{S³}σ₁∧σ₂∧σ₃=16π². Proper time is τ, conformal angular time dη=dτ/a, δ=c/a, and w=dδ/dη=ċ−δȧ. The Levi–Civita rotation coefficients are Γ₁=Γ₂=δ/2, Γ₃=1−δ²/2. The boost coefficients k₁=k₂=ȧ, k₃=ċ, up to an immaterial simultaneous sign if the time coframe is reversed. Let X_i=Γ_i J_i+k_i K_i act in the actual real four-vector Lorentz representation, whose trace pairing is Tr(J_iJ_j)=−2δ_ij, Tr(K_iK_j)=+2δ_ij, and Tr(J_iK_j)=0. Brackets [J,J]=εJ,[J,K]=εK,[K,K]=−εJ. Pull back the true connection to the spatial slice as Σ_i X_i σ_i.

For Chern–Simons convention Tr(ω∧dω+(2/3)ω³), its signed density coefficient is

    cs_L = −Σ_i Tr(X_i²)+2Tr(X₁[X₂,X₃])
         = 2Σ Γ_i²−4Γ₁Γ₂Γ₃ −2Σ k_i²
            +4(Γ₁k₂k₃+Γ₂k₁k₃+Γ₃k₁k₂)
         = (δ²−1)²+1−2w².

The reduction of three independent quadratic extrinsic terms to **minus twice the square of the anisotropic shear** is essential. Pure isotropic expansion does not contribute. The spatial rotation-only primitive cs_Γ omits −2w². Stokes on [t₀,t₁]×S³ gives the true ∫Tr(R∧R)/(16π²)=Δcs_L in orientation dt∧σ₁∧σ₂∧σ₃. The equality uses the same smooth frame on the slab; a continuous change of frame has the same winding at either end and does not affect the difference.

For the purely rotational real Barbero connection with coefficients Γ_i+γk_i instead, its adjoint/vector trace primitive is cs_γ=2Σ(Γ_i+γk_i)²−4Π(Γ_i+γk_i). The **even** combination is

    (cs_γ+cs_{−γ})/2=cs_Γ+2γ² w²,

with an opposite sign relative to the Lorentzian boost contribution. Thus cs_L=(1+γ⁻²)cs_Γ−(cs_γ+cs_{−γ})/(2γ²). These formulas do not require a complex self-dual connection. The reflected coefficients refer to the comparison connection 2Γ−A, not a second independently postulated canonical variable. Even more directly, the two signed real holonomies from the previous packet determine γw=A₃−δA₁−1+δ²; metric area and volume give δ. A single unprocessed Chern–Simons value of A is not the Lorentzian bulk charge.

## Independent spin spectrum and the real boundary term

For invertible (noncrossing) compact Berger endpoints the intrinsic Weyl eta invariant in the orientation of the preceding spectral-flow note is η_D(δ)=−(δ²−1)²/6+2S(δ), with S the multiplicity-weighted cumulative number of negative-to-positive crossings as δ grows from 1 ([Bakas–Lüst, App. D, Eq. (D.48)](https://arxiv.org/pdf/1103.5693)). The sign of spectral flow is fixed here by following the actual branch δ/4−1. Comparing this independently known spectrum to the explicit actual Lorentzian curvature primitive above gives

    SF = Δη_D/2 + ∫Tr(R∧R)/(192π²) + Δ(w²)/6 .

No integer continuation or asymptotic adjustment of the last term is allowed. This is the signed Weyl spectral-flow/index identity in our conventions, not by itself a formula for an arbitrary state's expectation of normal-ordered axial charge. The non-product correction is essential: the general Lorentzian index theorem of [Bär–Strohmaier](https://arxiv.org/abs/1506.00959) includes a boundary transgression depending on the second fundamental form, whereas the simple QFT formula in their [chiral-anomaly paper](https://arxiv.org/abs/1508.05345) assumes a product collar for its no-transgression version. The biaxial identity here follows directly from the two independent computations, without imposing that product-collar hypothesis or Wick-rotating the time evolution. The endpoint term is derived for zero torsional backreaction and no gauge field.

On the true μ=m/ℓ=6 vacuum slice, x=t/ℓ from 0 to 1, the endpoint pairs (δ²,w) are (4,12) and (12,−7). At x=1/2 the squashing squared is 432/25>16 and the two eigendirections really did cross up and back. At the two specified endpoints S vanishes, so twelve times the three terms in order are

    6 Δη_D = −112,       ∫Tr(R∧R)/(16π²)=302,       2Δw²=−190.

Their sum is exactly zero. The bulk curvature is genuinely nonzero; bulk plus intrinsic eta alone instead gives 190/12=95/6. On the truncated rising portion x=0→1/2 the corrected expression gives +2, not just a cancellation at equal spectral counts.

## Why a Fredholm index survives absence of a naive Fock particle counter

Within each actual finite (L,u) block the index of P⁻_final U P⁻_initial as a map of negative-energy spaces is simply the difference of their dimensions, whether or not individual amplitudes transition. For all large L the evolution is diagonal modulo off-diagonal O(1/L) uniformly by the two rotating-frame estimates in the companion note. Hence the full off-diagonal map is **compact**, and its high-spin diagonal compression has a bounded inverse (its singular values approach 1). The integer Fredholm index is the sum of the finite changes above. Compact does not mean Hilbert–Schmidt. Even on this *same* 0→1 slab, at small nonzero |u| the end mismatch in the instantaneous frame has two generally oscillating terms with noncancelling minimum magnitude: to order 1/L their positive magnitudes are |w| |u|√(1−u²)/(2δ²D³) at the two ends. Their ratio tends to (12/4)/(7/12)=36/7 as u→0. It remains >1 on a fixed nonzero u interval. The triangle inequality and uniform O(L⁻²) remainder give a lower bound c/L on that whole angular band. O(L²) states per shell then prohibit a Hilbert–Schmidt off-diagonal map, in spite of the bona fide index zero. A smaller interval with a turning start gives the exact linear-number coefficient as previously shown.

This separates the regulated local gravitational anomaly test, the integer index, and a Fock number in a chosen polarization. The first two do not repair the instantaneous Fock vacuum; the previously given shear-dependent correction does. KSTaubPontryagin checks the real three-vector Lorentz bracket, trace-based primitive, even Barbero versus true Lorentzian identity, and integer endpoint arithmetic. Differential topology, intrinsic eta formula and Hilbert-space completion are analytical, not asserted to be Lean-checked.
