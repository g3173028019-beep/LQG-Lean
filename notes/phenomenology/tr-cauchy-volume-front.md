[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact original-volume Cauchy characteristics, and the wave that escapes at the unprojected clock horizon

This sharpens the vector, not just its survival amplitude, in [the signed/physical Cauchy comparison](tr-original-cauchy-kernel.md). Fix the same original `H=Θβ/(12πG)`, γ>0, any real separated β, and write `g_p(s)=s exp(−p s)` in radial L²(ds/s). For p=sinh x>0, |u|<x, the **entire original signed gravitational Cauchy vector** is
```
 cos(u√H)g_p = [cosh(x+u) g_(sinh(x+u)) + cosh(x−u) g_(sinh(x−u))]/(2cosh x),
 [sin(u√H)/√H]g_p = [exp(−s sinh(x−u))−exp(−s sinh(x+u))]/(2cosh x).
```
Here negative gravity energies use their real cosh/sinh continuations. The signs and two strengths are fixed by the original operator: `H g_p=−[(1+p²)∂p²+3p∂p+1]g_p`, and `cosh x ·g_(sinh x)` flattens this differential expression to −∂x². To prove the vector identities without assuming uniqueness of arbitrary unstable PDE data, apply the established mixed transform. The true reduced `cosh x` profiles are `exp(−νx)` on the negative tower and a constant combination of exp(±ikx) on the positive continuum. Ordinary symmetric translation is exactly the right multiplier at *every* energy. Time integration yields the second equation, still on actual radial vectors.

The original positive projected profile `Bβ(x)=cosh x Πβ g_(sinh x)` for x>0 instead extends as a Hilbert-valued function to all real x via its calibrated continuum `sqrt(2k/sinh πk) Re[uβ(k) exp(−ikx)]`; the expression is holomorphic as a superposition of the two exponentials on |Im x|<π/2. Thus its physical cosine evolution is the half sum of translates for *all* scalar clocks. Bβ at x<0 is a physical spectral continuation, not the projection of a divergent radial `s exp(+|p|s)` vector. At the origin the source wall induces the dispersive coherent-coordinate boundary law `sinβ tanh(π√H₊/2) ∂xBβ(0)=cosβ √H₊ Bβ(0)`; it is Dirichlet for horizontal, Neumann for vertical. Multiplying the known real/imaginary parts of uβ proves this, with the exponential spectral cutoff inherent in the probe ensuring the domains. This coherent-coordinate boundary is not a point particle at finite cosmological proper time.

## The actual n-distribution of what diverges

The calibrated Laguerre image yields exactly, using its ordinary polynomial generating function,
```
 ⟨Ue_n,g_p⟩ = −[2γ√n/(1+γp)²] r(p)^(n−1),   r(p)=(γp−1)/(γp+1).
```
Indeed integrate `X exp(−(1+γp)X/2) L¹_(n−1)(X)` in X; the integral equals `n(b−1)^(n−1)/b^(n+1)`, b=(1+γp)/2. Thus the first signed Cauchy state is exactly a sum of two original geometric tapes, not an asymptotic comparison to a continuum state. For any nonzero finite initial tape f with largest occupied index m and coefficient f_m, set `ℓ=asinh(1/γ)`, `δ=ℓ−|u|↓0` and `ε=1−r(sinh δ)²∼4γδ`. In the signed Cauchy state divided by its kinematic norm,
```
 ε N ⇒ Gamma(shape=2m, rate=1), with convergence of every fixed positive moment,
 ||cos(u√H)f|| ∼ |f_m|√((2m−1)!)/[2√m (m−1)! (1+γ²)^(m/2)] · δ^(−m).
```
The leading normalized alternating carrier also satisfies `||(D+4γ²)ψ_u||→0` and `||H_r ψ_u||→0` on the *kinematic* tape. Its positive-gravity sector probability vanishes as O(δ^(2m)), because `||Πβ cos(u√H)f||≤||Πβ f||`. The escaping front therefore is not the physical de Sitter transition: here the kinematic signed density approaches its **negative** lower edge, and the true positive scalar universe does not suffer this blow-up.

To check the assertions, use `Ue_m=−[2/(γ√m)]L¹_(m−1)(−(2/γ)∂p) g_p|_(p=1/γ)`. The plus-going translate stays at a strictly positive Laplace parameter with bounded geometric tails. Differentiating the other translate at p=1/γ gives r_-^(n−1)√n times a polynomial of degree m−1 in n with smooth coefficients as δ↓0; here r_-=r(sinh δ). Only the highest initial site contributes to the leading term. At δ=0, the coefficient of n^(m−1) is
```
 f_m (−1)^(m−1) 2^(2m−1) / [√m (m−1)! cosh(ℓ)^m].
```
This follows since the leading signed Laguerre differential multiplier is `−(2/γ)^m/[√m(m−1)!]`, the translating coherent's prefactor is `−γ/cosh ℓ` and `∂p r_-/r_-→−2γ/cosh ℓ`. Finite lower powers and the second packet are negligible in all the claimed rescaled moments. The elementary sum `Σn^(2m−1) (1−ε)^(n−1) ∼ Γ(2m)ε^(−2m)` and its weighted Riemann sums give the norm and Gamma law. Polynomially weighted tails are dominated after scaling by an exponential. For m=1 the normalized single coherent branch's finite upper-tail probability is exactly `(1−ε)^M [1+Mε]` for every M; it is not a cutoff-independent extrapolation of an infinite-volume limit.

Since the window mass concentrates on n∼1/ε, each fixed shift of the dominant normalized tape is asymptotically multiplication by (−1)^r in norm: on compact positive εn intervals its smooth amplitude ratio tends to one and r_-→−1, and the omitted lower/upper window tails vanish. The finite-width source D and Hubble have coefficients tending to their actual symbols there, d(π)=−4γ², d′(π)=0. This proves the stated readout, including all finite-tape interference. These signed Cauchy vectors do not exist at the horizon itself.

Stock Lean `ThiemannCauchyVolumeFront` a56890017100 checks the source radial-to-parameter transport, no-drift characteristic, normalized finite geometric-window tail/scale and alternating density value. Spectral translation and the true Hilbert-space/Gamma-limit calculation above remain analytic.
