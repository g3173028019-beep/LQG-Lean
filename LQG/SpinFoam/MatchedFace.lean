import LQG.SpinFoam.CoherentNormalization

/-! Nonzero exact normalization test at any common Lorentz frame, with no
small-spin restriction. It tests the normalization, boundary dual, and the
real projective measure at once. -/
namespace LQG.SpinFoam
open Complex MeasureTheory LightlikePort
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem matched_same_frame_value (γ : ℝ) (n : ℕ) (X : Frame) (eta : Spinor) (hy : sizeSq eta=1) :
    (∫ u, chartDensity γ n X X (antipode eta) eta u) = ((Real.pi/((n:ℝ)+1):ℝ):ℂ) := by
  rw [coherent_face_as_inner n γ X X (antipode eta) eta ((sizeSq_antipode _).trans hy) hy,
      principalSeries_inner,inner_self_eq_norm_sq_to_K]
  change ((‖coherentVector n (γ*(n/2:ℝ)) (antipode eta) ((sizeSq_antipode _).trans hy)‖:ℝ):ℂ)^2 = _
  rw [← Complex.ofReal_pow,coherentVector_normalization] 

theorem matched_weighted_face (γ : ℝ) (n : ℕ) (X : Frame) (eta : Spinor) (hy : sizeSq eta=1) :
    (coherentPhase γ*((n:ℂ)+1)) * (∫ u, chartDensity γ n X X (antipode eta) eta u) =
      (Real.pi:ℂ)*coherentPhase γ := by
  rw [matched_same_frame_value _ _ _ _ hy]
  push_cast
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n:ℝ)+1 ≠0 by positivity)
  field_simp

theorem matched_weighted_modulus (γ : ℝ) (n : ℕ) (X : Frame) (eta : Spinor) (hy : sizeSq eta=1) :
    ‖(coherentPhase γ*((n:ℂ)+1)) * (∫ u, chartDensity γ n X X (antipode eta) eta u)‖=1 := by
  rw [matched_weighted_face _ _ _ _ hy,norm_mul,norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    coherentPhase_norm,mul_inv_cancel₀ Real.pi_ne_zero]

#print axioms matched_same_frame_value
#print axioms matched_weighted_modulus
end
end LQG.SpinFoam
