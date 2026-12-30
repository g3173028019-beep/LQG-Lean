import LQG.SpinFoam.HermitianChart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Feynman parameter for the actual (1,u) face chart. The mixed determinant is
controlled by a single invariant of the two future unit normals, not by separate
frame-dependent distortion constants. -/
namespace LQG.SpinFoam
open Complex Set MeasureTheory intervalIntegral
open scoped ComplexConjugate
noncomputable section

def HermForm.mix (H K : HermForm) (t : ℝ) : HermForm where
  aa := (1-t)*H.aa+t*K.aa
  bb := ((1-t:ℝ):ℂ)*H.bb+(t:ℂ)*K.bb
  cc := (1-t)*H.cc+t*K.cc

def HermForm.crossTerm (H K : HermForm) : ℝ :=
  H.aa*K.cc+K.aa*H.cc-2*(H.bb*conj K.bb).re

theorem mixed_chart_value (H K : HermForm) (t : ℝ) (z : ℂ) :
    (H.mix K t).chartQ z = (1-t)*H.chartQ z+t*K.chartQ z := by
  simp [HermForm.mix,HermForm.chartQ,mul_re,mul_im]
  ring

theorem mixed_determinant (H K : HermForm) (t : ℝ) :
    (H.mix K t).det=(1-t)^2*H.det+t^2*K.det+t*(1-t)*H.crossTerm K := by
  simp [HermForm.det,HermForm.mix,HermForm.crossTerm,normSq_apply,add_re,add_im,mul_re,mul_im]
  ring

theorem lorentz_separation_squares (H K : HermForm) (h : H.det=1) (k : K.det=1) :
    H.cc*K.cc*(H.crossTerm K-2) = (H.cc-K.cc)^2 +
      normSq ((K.cc:ℂ)*H.bb-(H.cc:ℂ)*K.bb) := by
  unfold HermForm.det at h k
  simp only [HermForm.crossTerm,normSq_apply,sub_re,sub_im,mul_re,mul_im,
    ofReal_re,ofReal_im,conj_re,conj_im,zero_mul,add_zero] at *
  linear_combination K.cc^2 * h + H.cc^2 * k

theorem frame_separation_ge (X Y : Frame) : 2 ≤ (fromFrame X).crossTerm (fromFrame Y) := by
  have h := lorentz_separation_squares _ _ (frame_form_det X) (frame_form_det Y)
  have hp := mul_pos (frame_form_cc_pos X) (frame_form_cc_pos Y)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp (h ▸ add_nonneg (sq_nonneg _) (normSq_nonneg _)))

theorem frame_mixed_det (X Y : Frame) (t : ℝ) :
    ((fromFrame X).mix (fromFrame Y) t).det =
      1+t*(1-t)*((fromFrame X).crossTerm (fromFrame Y)-2) := by
  rw [mixed_determinant,frame_form_det,frame_form_det]
  ring

theorem frame_mixed_pos (X Y : Frame) {t : ℝ} (h : t ∈ Icc 0 1) :
    0 < ((fromFrame X).mix (fromFrame Y) t).cc ∧
      1 ≤ ((fromFrame X).mix (fromFrame Y) t).det := by
  constructor
  · change 0 < (1-t)*(fromFrame X).cc + t*(fromFrame Y).cc
    rcases lt_or_eq_of_le h.2 with ht | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) (frame_form_cc_pos X))
        (mul_nonneg h.1 (frame_form_cc_pos Y).le)
    · simpa using frame_form_cc_pos Y
  · rw [frame_mixed_det]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2))
      (sub_nonneg.mpr (frame_separation_ge X Y)))

/-- Real Feynman parameter integral with both positive denominators, including coincidence. -/
theorem inverse_pair_parameter {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    (∫ t in (0:ℝ)..1, (((1-t)*A+t*B)^2)⁻¹) = (A*B)⁻¹ := by
  by_cases eq : A=B
  · subst B
    have he (t : ℝ) : (1-t)*A+t*A=A := by ring
    simp_rw [he]
    simp [sq]
  have ne : B-A≠0 := sub_ne_zero.mpr (Ne.symm eq)
  let D := fun t:ℝ => (1-t)*A+t*B
  have dp (t : ℝ) : HasDerivAt D (B-A) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const A).add
      ((hasDerivAt_id t).mul_const B) using 1
    · rfl
    · ring
  have pos (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<D t := by
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hA) (mul_nonneg ht.1 hB.le)
    · simpa [D] using hB
  let F := fun t : ℝ => -(D t)⁻¹ / (B-A)
  have der (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt F ((D t)^2)⁻¹ t := by
    rw [uIcc_of_le zero_le_one] at ht
    convert (((dp t).inv (pos t ht).ne').neg.div_const (B-A)) using 1
    field_simp
  have cont : ContinuousOn (fun t => ((D t)^2)⁻¹) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (((dp t).continuousAt.pow 2).inv₀ (pow_ne_zero _ (pos t ht).ne')).continuousWithinAt
  rw [show (fun t => (((1-t)*A+t*B)^2)⁻¹) = (fun t => ((D t)^2)⁻¹) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable]
  simp [F,D]
  field_simp
  ring

#print axioms lorentz_separation_squares
#print axioms frame_mixed_pos
#print axioms inverse_pair_parameter
end
end LQG.SpinFoam
