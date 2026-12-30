[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A primitive for the KS gauge/diffeomorphism phase on the everywhere rank-three stratum

## Statement and conventions

For a smooth everywhere nondegenerate densitized SU(2) triad E on a compact oriented 3-manifold, in the fixed global gauge trivialization used to define the background exponentials, the KS phase α(a,E) is an exact **real** coboundary for every admissible orientation-preserving combined transformation a=(g,φ). In particular **no such triad admits a nontrivial stabilizer rephasing**, not just a generic triad or a connected stabilizer. The sector restriction is essential: no assertion is made for rank-changing E, rank one or two, or noncompact falloff. A global frame/sign may be chosen separately on the connected components. SU(2) bundle automorphisms here are the ones to which the phase formula (14) of the reference applies.

[Campiglia–Varadarajan 1311.6117, §II, eq. (14), §IV.2 and App. A.3](https://arxiv.org/html/1311.6117) define α=∫⟨φ_*Eᵃ, g⁻¹∂ₐg⟩ and ask whether a symmetric rank-three triad can have a nontrivial rephasing. Use τᵢ=−iσᵢ/2 or a positively oriented quaternion basis τᵢ=eᵢ/2, [τᵢ,τⱼ]=εᵢⱼₖτₖ and ⟨τᵢ,τⱼ⟩=δᵢⱼ. Denote the equivalent adjoint-valued two-form by Σᵢ.

## Global primitive, calculated without a choice of spin connection

Let Eₓ,Eᵧ,E_z be the three internal row vectors of the spatial density in an oriented chart; D=Eₓ·(Eᵧ×E_z), s=sgn D, and θₓ=(Eᵧ×E_z)/√|D| with cyclic definitions. This is a canonical coframe as θᵢ=θₐᵢ dxᵃ; Σᵢ=(s/2) εᵢⱼₖ θⱼ∧θₖ. The double-cofactor identity gives the reconstruction for either orientation of E. Under an orientation-preserving chart change θ transforms as a true one-form; under an SU(2) rotation it transforms in the ordinary adjoint representation. The inverse square root is smooth on this stratum. Define
    Θ(E) = (1/2) ∫ s Σᵢ θᵢ ∧ dθᵢ .
Here Σᵢ before θ denotes the sum over colours, not the electric two-form. Θ depends on the same global internal trivialization as α; it is not asserted to be gauge invariant. It is an ordinary, finite integral of a smooth top form on the compact space.

For a pure rotation put R=Ad_g, wᵢτᵢ=g⁻¹dg. In the pulled-back coframe, RᵀdR = [w]×. The transformed density consists of the original plus twice s Σᵢ wᵢ∧Σᵢ: explicitly
    Σᵢ (Rθ)ᵢ∧d(Rθ)ᵢ − Σᵢ θᵢ∧dθᵢ = − Σⱼₖ (Rᵀ dR)ⱼₖ ∧ θⱼ ∧ θₖ = 2s Σᵢ wᵢ∧Σᵢ .
For a diffeomorphism, θ∧dθ pulls back or pushes forward naturally and its top-form integral does not change. Apply this to φ_*θ and then the finite rotation g:
    Θ(aE) − Θ(E) = ∫ Σᵢ wᵢ ∧ φ_*Σᵢ = α(a,E).
This is equality of real numbers, not a mod-2π choice of logarithm, so it applies to disconnected symmetries, possible large gauge lifts within the stated action, and all nonzero signs of the determinant. At aE=E it immediately gives α=0. The rephased basis |s,E⟩′=exp(iΘ(E))|s,E⟩ transforms without this particular phase on the full nondegenerate stratum. This does not establish all diffeomorphism-averaging identifications or extend the redefinition to rank-changing labels.

**Independent check:** the unique torsion-free spin connection Γ(E) is natural under pullback and transforms as Γ(aE)=Ad_g(φ_*Γ(E))−dg g⁻¹. Pair with aE and integrate to obtain the same coboundary from −∫⟨E,Γ(E)⟩. No boundary integration by parts and no field equations are needed. The primitive uses the coframe and its first jet, not a Wilson observable or a new physical action.

## Exact check levels

- **KSRankThreeCoframe**: signed recovery through the genuine row cofactors, conjugation and volume.
- **KSCartanSurfacePhase**: exact local oriented three-form and the 2× KS phase using all six derivatives.
- **KSActualMaurerCartanJet**: pointwise body tangent determined by a differentiable unit quaternion, genuine derivative of g v g⁻¹ and exact factor of 2 for τ=e/2.
- **KSCartanJacobianDensity**: actual chart Jacobian and all mixed second derivatives; Hessian symmetry cancels them in dθ; the remaining 3-form scales with the true determinant.
- **KSRankThreeActualAutomorphism**: signed-area density, inverse coframe normalization, combined SU(2)+coordinate transformation and full finite local primitive identity.

These five are stock Lean targeted receipts; the general compact-manifold integration/change-of-variables step is a separate written argument, not a claim about a kernel-checked manifold-integration library. The result settles the specific everywhere-nondegenerate kinematical phase question in those assumptions; no novelty or priority conclusion is implied. In particular it does not cure the rank-one rephasing from ∫Xᵃ∂ₐθ, for which the coframe inversion used here is not defined.

Ordinary pinned source **KSRealRankThreeIntegral** (uncompiled) adds |det E| square-root recovery, transformation of the true real coframe, actual fderiv determinant, and the local KS charge integral as a difference by the Lebesgue change-of-variables theorem on arbitrary injective measurable chart pieces. Global patching on compact oriented manifolds remains the written top-form argument.
