import LQG.SpinFoam.RepairScreenedEnergy
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory LightlikePort
open scoped InnerProductSpace
noncomputable section

def screenP (n:ℕ)(γ:ℝ)(v:L2C):L2C:=actualMagneticProjector n γ 1 v

theorem screenP_norm_sq (n:ℕ)(γ:ℝ)(v:L2C):
    ‖screenP n γ v‖^2=screenEnergy n γ 1 v:=by
  have h:=actualMagneticProjector_energy n γ 1 (screenP n γ v)
  unfold screenP at *
  rw [actualMagneticProjector_idem] at h
  simp_rw [actualMagneticProjector_inner] at h
  simpa [screenEnergy,inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow] using h

theorem screenP_perp (n:ℕ)(γ:ℝ)(v:L2C):
    ⟪screenP n γ v,v-screenP n γ v⟫_ℂ=0:=by
  unfold screenP
  conv_lhs => lhs; unfold actualMagneticProjector
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro j _
  rw [inner_smul_left,inner_sub_right,actualMagneticProjector_inner,sub_self,mul_zero]

theorem screenP_remainder_norm_sq (n:ℕ)(γ:ℝ)(v:L2C) (hv:‖v‖=1):
    ‖v-screenP n γ v‖^2=1-screenEnergy n γ 1 v:=by
  have h:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℂ)
    (screenP n γ v) (v-screenP n γ v) (screenP_perp n γ v)
  rw [add_comm,sub_add_cancel,hv] at h
  have hp:=screenP_norm_sq n γ v
  simp only [pow_two] at hp ⊢
  linarith

theorem screenP_remainder_coeff (n:ℕ)(γ:ℝ)(v:L2C)(j:MagIx n):
    ⟪translatedMagnetic n γ 1 j,v-screenP n γ v⟫_ℂ=0:=by
  rw [inner_sub_right,screenP,actualMagneticProjector_inner,sub_self]

#print axioms screenP_norm_sq
#print axioms screenP_perp
#print axioms screenP_remainder_norm_sq
end
end LQG.SpinFoam.Magnetic
