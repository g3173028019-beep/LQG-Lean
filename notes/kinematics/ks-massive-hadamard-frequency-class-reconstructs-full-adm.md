[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# One massive test Dirac covariance determines the complete marked vacuum ADM datum at a sharp frequency threshold

**The claim is about a Cauchy two-point singularity, not a single shot, not bare normal equivalence, and not a full quantum-gravity physical state.** Fix a smooth connected compact spin Cauchy manifold, time orientation, the marked half-density CAR and its geometric identification of triads (or quotient by the accompanying lift of a change of frame/coordinates), known Λ and a nonzero proper test mass m. Take pure Hadamard projectors Pᵢ from two true vacuum Einstein developments. Let L be any fixed positive elliptic intrinsic operator of order one for defining the frequency scale. Then
                     (P₂−P₁)L^(1/2) is Hilbert–Schmidt
if and only if the two marked initial metrics h and extrinsic curvatures K coincide. By contrast the unweighted Hilbert–Schmidt criterion at this fixed mass determines h and only the trace-free K. A positive frequency *moment of a covariance mismatch* distinguishes the final ambiguity; it is not a renormalized stress tensor.

## First threshold: the mass and shear obstructions cannot cancel

Use half-densities, Gaussian normal time and temporally transported orthonormal spin frames, K=ḣ/2. In a chiral basis write α=diag(σ,−σ), Σ=diag(σ,σ), β off-diagonal, {α,β}=0. The actual Cauchy Hamiltonian is H_t=D_t+mβ, with D_t the spatial massless Dirac and no arbitrary Barbero term. Projections P^s=1_{H_t<0} and the true P^Had have common principal symbol (1−α·n)/2. As in [Bär](https://ems.press/journals/jncg/articles/1379), even compact difference of those leading signs implies h₂=c⁻²h₁ pointwise in the common positive spin-frame map; else there is an order-zero cone of mismatch. For conformal data set ρ=|ξ|_{h₁}. Then ρ₂=cρ, n₂=n₁=n, and D₂=√c D₁√c exactly. In the two chiral blocks the dynamical adiabatic correction σ₋₁(P^Had−P^s)=Σ·(n×ṅ)/(4ρ), independent of the sign of the chirality. Subtracting those and the actual static signs gives, allowing variable proper masses in this formula alone,
σ₋₁(P₂−P₁) =
 −(m₂/c−m₁)β/(2ρ)
 −Σ·{n×[(K₂/c−K₁)n]}/(4ρ).
The conformal first-derivative terms cancel in the static sign (the principal anticommutator of [√c,sgn H] with the unit Clifford symbol vanishes). The curved-spacetime projector transport is the [Gérard–Stoskopf Hadamard construction](https://arxiv.org/abs/2108.11630); smooth ambiguities cannot change these coefficients. In the Frobenius square the first term is off-diagonal and the second block-diagonal, so **no directional or integrated cancellation between mass and shear** is possible. At fixed common m≠0 the usual CAR Hilbert–Schmidt criterion forces c=1 and S₂=S₁, S=K_TF. Conversely those conditions make the remaining difference order at most −2, hence Hilbert–Schmidt in dimension three.

For *massless* matter the same computation characterizes the expected conformal first Cauchy data: h₂=c⁻²h₁, S₂=c S₁ in their orthonormal frames. The free mean curvature change is the normal derivative of a spacetime conformal rescaling. This identifies the conformal first jet, not a theorem that the full spacetime developments are conformal.

## Second threshold: mass supplies a proper expansion clock

For common h,S, subtracting the vacuum momentum and scalar constraints forces H₂−H₁=d spatially constant (Hⱼ=tr Kⱼ/3), and d≠0 only if H₂=−H₁ on a CMC slice. The massless calculation in 'ks-equal-hadamard-folium-cmc-tidal-signature.md' identified ΔE_W=d S, the difference of the true electric Weyl tensors. With m≠0 there is an additional signal even at S=0. In the same frame the leading remaining order −2 matrix is
σ₋₂(Q) = [α·P_n^⊥(ΔE_W n) − i d m (α·n)β]/(4ρ²),      Q=P₂−P₁.
The two summands again lie in different chiral matrix blocks.

Here is the mass derivation without guessing a Bogoliubov coefficient. At the common slice ΔḊ=−dD because the extra metric velocity is a spatially constant homothety; the proper mass itself does not dilate. For its derivative contribution one can set D(s)=e^(−ds)D. Using {D,β}=0, the instantaneous sign numerator and denominator reduce to (D+e^(ds)mβ)/(D²+e^(2ds)m²)^(1/2). Thus exactly, up to the reference finite kernel convention,
ΔṖ^s = −(dm/2)(βD²−mD)(D²+m²)^(−3/2),
whose order −1 symbol is −dm β/(2ρ). The leading correction G=P^Had−P^s has no mass at order −1, and its derivative difference from the vacuum normal evolution is ΔĠ₋₁=d Σ·(n×S n)/(2ρ) as in the earlier full curved-slice calculation. Since the two full H are the same on this slice, their true evolutions give
[ρ A,σ₋₂(Q)]=i[−dmβ+d Σ·(n×S n)]/(2ρ),     A=α·n.
Idempotency fixes the off-diagonal-in-A solution uniquely; [A,Aβ]=2β gives the stated mass sign. No ultraviolet convention for finite occupation modes can change it.

The positive intrinsic-frequency mismatch obeys for rank-four Dirac and common h,S
‖Q |D|^(1/2) Π_Λ‖²_HS
= log(Λ/Λ₀)/(8π²) · ∫[ |ΔE_W|²/5 + m²d² ] dvol_h + O(1).
Directional Pauli trace and ∫|P_n^⊥ S n|²/(4π)=|S_TF|²/5 give the coefficient, with the local Weyl critical-order trace. If d≠0 the mass term gives a strictly positive logarithm even when Weyl curvature is identical. If d=0 then h,K agree, the marked vacuum developments agree locally by the Cauchy problem, and the Hadamard Cauchy difference is smooth; every finite positive frequency moment exists. Replacing the common intrinsic scale by any positive elliptic order-one scale does not change **finiteness**: its square root differs by an elliptic bounded order-zero comparison. In contrast, unweighted HS allows nonzero d, so the threshold statement is strict (any weight |D|^s with 0≤s<1/2 likewise leaves an order −2 difference Hilbert–Schmidt).

**Independent sharp example:** take two compact flat-torus de Sitter patches with scale factors a=e^(+Ht), a=e^(−Ht), H>0, Λ=3H² and common a(0)=1, time orientation and spin structure. Both are genuine vacuum, both have zero shear and electric and magnetic Weyl, and the induced h is the same. Their massless conformal Cauchy vacuum can be identical. Their massive Hadamard folia still agree, but the frequency-mismatch coefficient is m²H²V/(2π²)>0. They are related by reversing the time orientation, which the experiment fixed. The earlier flat/curved Kasner example shows a nontrivial ambiguity even without such a time-reversal equivalence.

**Status and interpretation.** This reconstructs the classical initial data up to the stated physical marking/frames from the UV equivalence class of a specified massive probe; it does not quantize h,K, prove unique interacting dynamics, or measure the global calendar time. The stock source checks Clifford-sector norm/commutator and genuine de Sitter arithmetic. The actual operator derivative, Hadamard transport, ADM uniqueness and weighted trace are analytic; the normal-state criterion is [Araki](https://doi.org/10.2977/prims/1195193913).