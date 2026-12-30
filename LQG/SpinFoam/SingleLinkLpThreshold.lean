import LQG.SpinFoam.FixedRaysHaar
import LQG.SpinFoam.UniformFaceBound

/-! Sharp strong Lᵖ threshold (p≥0) of an actual coherent Lorentzian EPRL
link with fixed normalized source and sink. All finite j and real γ;
no auxiliary polarizations, spin sum, or regulator in the final answer. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Real Filter Set LightlikePort Laplace Edge
open scoped ENNReal
noncomputable section

def linkMoment(γ p:ℝ)(n:ℕ)(ξ η:Spinor):ℝ≥0∞:=
  ∫⁻G:Frame,ENNReal.ofReal (‖physicalFace γ n 1 G ξ η‖^p) ∂haarC

theorem superquadratic (γ p:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(hp:2<p):
    linkMoment γ p n ξ η < ⊤:=by
  let C:=ENNReal.ofReal ((16:ℝ)^p)
  have H:linkMoment γ p n ξ η ≤ ∫⁻G:Frame,C*sphericalENN G^p ∂haarC:=by
    apply lintegral_mono;intro G
    have B:=face_dimension_free γ n 1 G hx hy
    rw [inv_one,one_mul] at B
    calc
      ENNReal.ofReal (‖physicalFace γ n 1 G ξ η‖^p) ≤ ENNReal.ofReal ((16*sphericalBound (coshDist G))^p):=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) B (by linarith))
      _ = C*sphericalENN G^p:=by
        rw [Real.mul_rpow (by norm_num) (sphericalBound_pos G).le,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ←ENNReal.ofReal_rpow_of_pos (sphericalBound_pos G)];rfl
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (radial_group_integrable hp))

theorem subquadratic (γ p:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(hp:0 ≤ p)(bound:p ≤ 2):
    linkMoment γ p n ξ η=⊤:=by
  have lower:(∫⁻G:Frame,ENNReal.ofReal (‖physicalFace γ n 1 G ξ η‖^2) ∂haarC) ≤ linkMoment γ p n ξ η:=by
    apply lintegral_mono;intro G;apply ENNReal.ofReal_le_ofReal
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (physical_norm_at_most_one γ n 1 G hx hy) hp bound
  rw [fixed_rays_quadratic γ n hx hy] at lower;exact top_unique lower

theorem sharp_link_threshold (γ p:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)(hp:0 ≤ p):
    linkMoment γ p n ξ η < ⊤ ↔ 2<p:=by
  constructor
  · intro H;by_contra! h;exact H.ne (subquadratic γ p n hx hy hp h)
  · exact superquadratic γ p n hx hy
#print axioms sharp_link_threshold
end
end LQG.SpinFoam.Magnetic
