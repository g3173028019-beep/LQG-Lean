import LQG.SpinFoam.SingleLinkLpThreshold

/-! A common *single, integrated*, noncompact Lorentz frame shared by d
generally distinct minimal-K coherent links admits uniform absolute
integration at d≥3; compact intertwiner contractions by finite sums can then
be performed. At valence two an adjoint-identical pair is the sharp failure.
This is not a large-spin sum, a melonic self-energy, or the four-frame vertex. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Finset Filter LightlikePort Laplace Edge
open scoped ENNReal
noncomputable section

def linkProduct {d:ℕ}(γ:ℝ)(n:Fin d→ℕ)(ξ η:Fin d→Spinor)(G:Frame):ℂ:=
    ∏i:Fin d,physicalFace γ (n i) 1 G (ξ i) (η i)

theorem multiple_link_common_boost {d:ℕ}(hd:3 ≤ d)(γ:ℝ)(n:Fin d→ℕ)(ξ η:Fin d→Spinor)
  (hx:∀ i,sizeSq (ξ i)=1)(hy:∀i,sizeSq (η i)=1):
  (∫⁻G:Frame,ENNReal.ofReal ‖linkProduct γ n ξ η G‖ ∂haarC) ≤
      ENNReal.ofReal ((16:ℝ)^d)*∫⁻G:Frame,sphericalENN G^(d:ℝ) ∂haarC:=by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono;intro G
  have B(i:Fin d):‖physicalFace γ (n i) 1 G (ξ i) (η i)‖ ≤ 16*sphericalBound (coshDist G):=by
    simpa using face_dimension_free γ (n i) 1 G (hx i) (hy i)
  have P:‖linkProduct γ n ξ η G‖ ≤ (16*sphericalBound (coshDist G))^d:=by
    simp only [linkProduct,norm_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (g:=fun _i:Fin d=>16*sphericalBound (coshDist G)) (s:=univ) (fun _ _=>norm_nonneg _) (fun i _=>B i)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * (ENNReal.ofReal (sphericalBound (coshDist G)))^(d:ℝ)
  rw [ENNReal.rpow_natCast,←ENNReal.ofReal_pow (sphericalBound_pos G).le,←ENNReal.ofReal_mul (by positivity),←mul_pow]
  exact ENNReal.ofReal_le_ofReal P

theorem multiple_link_absolute {d:ℕ}(hd:3 ≤ d)(γ:ℝ)(n:Fin d→ℕ)(ξ η:Fin d→Spinor)
  (hx:∀i,sizeSq (ξ i)=1)(hy:∀i,sizeSq (η i)=1):
  (∫⁻G:Frame,ENNReal.ofReal ‖linkProduct γ n ξ η G‖ ∂haarC)<⊤:=
  (multiple_link_common_boost hd γ n ξ η hx hy).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (radial_group_integrable (by exact_mod_cast (show 2<d by omega))))

theorem forward_backward_pair (γ:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    (∫⁻G:Frame,ENNReal.ofReal ‖physicalFace γ n 1 G ξ η*star (physicalFace γ n 1 G ξ η)‖ ∂haarC)=⊤:=by
  simpa only [norm_mul,norm_star,←sq] using fixed_rays_quadratic γ n hx hy
#print axioms multiple_link_absolute
#print axioms forward_backward_pair
end
end LQG.SpinFoam.Magnetic
