import LQG.SpinFoam.CoherentWedge
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Genuine SL(2,C) labels; the spinor transported to an end of a wedge is
Z_ab = X_a† z_ab, not an SU(2) rotation or a free independent spinor.
The results apply even to pure boosts and to noncompact boost sequences. -/
namespace LQG.SpinFoam

open Complex
open scoped ComplexConjugate
abbrev Frame := Matrix.SpecialLinearGroup (Fin 2) ℂ

noncomputable def transport (X : Frame) (z : Spinor) : Spinor :=
  (conj (X.val 0 0) * z.1 + conj (X.val 1 0) * z.2,
   conj (X.val 0 1) * z.1 + conj (X.val 1 1) * z.2)

theorem transport_determinant (X : Frame) (z w : Spinor) :
    areaDet (transport X z) (transport X w) = areaDet z w := by
  have hd : X.val 0 0 * X.val 1 1 - X.val 0 1 * X.val 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans X.property
  have hc := congrArg (fun t : ℂ => conj t) hd
  simp only [map_sub, map_mul, map_one] at hc
  calc
    _ = (conj (X.val 0 0) * conj (X.val 1 1) -
          conj (X.val 0 1) * conj (X.val 1 0)) * areaDet z w := by
            unfold areaDet transport
            ring
    _ = _ := by rw [hc,one_mul]

theorem transport_ne_zero (X : Frame) {z : Spinor} (hz : z ≠ (0,0)) :
    transport X z ≠ (0,0) := by
  intro h
  apply hz
  have h₁ := transport_determinant X z (0,1)
  have h₂ := transport_determinant X z (1,0)
  rw [h] at h₁ h₂
  apply Prod.ext
  · simpa [areaDet] using h₁.symm
  · simpa [areaDet] using h₂.symm

theorem transport_scale (X : Frame) (c : ℂ) (z : Spinor) :
    transport X (scale c z) = scale c (transport X z) := by
  apply Prod.ext <;> simp [transport,scale] <;> ring

theorem sizeSq_scale (c : ℂ) (z : Spinor) : sizeSq (scale c z) = normSq c * sizeSq z := by
  simp [sizeSq,scale,mul_add]

theorem herm_scale_left (c : ℂ) (u v : Spinor) :
    herm (scale c u) v = conj c * herm u v := by
  simp [herm,scale,mul_add,mul_assoc]

theorem herm_scale_right (c : ℂ) (u v : Spinor) :
    herm u (scale c v) = c * herm u v := by
  simp only [herm,scale]
  ring

theorem projection_scale {c : ℂ} (hc : c ≠ 0) (z xi : Spinor) :
    projection (scale c z) xi = projection z xi := by
  unfold projection
  rw [herm_scale_left, sizeSq_scale, normSq_mul, normSq_conj]
  exact mul_div_mul_left _ _ (normSq_pos.mpr hc).ne'

/-- The scalar in Eq. (18) for the *same* projective spinor in the two Lorentz frames. -/
noncomputable def lorentzRatio (X Y : Frame) (z xi eta : Spinor) : ℝ :=
  wedgeRatio (transport X z) (transport Y z) xi eta

theorem lorentzRatio_projective (X Y : Frame) {c : ℂ} (hc : c ≠ 0) (z xi eta : Spinor) :
    lorentzRatio X Y (scale c z) xi eta = lorentzRatio X Y z xi eta := by
  simp [lorentzRatio,wedgeRatio,transport_scale,projection_scale hc]

theorem saturated_iff_aligned (X Y : Frame) {z xi eta : Spinor}
    (hz : z ≠ (0,0)) (hxi : sizeSq xi = 1) (heta : sizeSq eta = 1) :
    lorentzRatio X Y z xi eta = 1 ↔
      (∃ c, xi = scale c (transport X z)) ∧ (∃ d, antipode eta = scale d (transport Y z)) :=
  wedgeRatio_eq_one (transport_ne_zero X hz) (transport_ne_zero Y hz) hxi heta

#print axioms transport_determinant
#print axioms lorentzRatio_projective
#print axioms saturated_iff_aligned
end LQG.SpinFoam
