import LQG.Kinematics.SpinAxis
/-! The explicit unit-axis family is a one-parameter subgroup. -/
noncomputable section
namespace LQG.Kinematics.Graph.SpinAxis
open Complex Matrix

theorem curve_add (n : Direction) (s t : ℝ) :
    curve n (s+t) = curve n s * curve n t := by
  apply Subtype.ext
  ext i j
  change (curve n (s+t)).val i j = ((curve n s).val * (curve n t).val) i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [curve, pairMat, spinA, spinB, Matrix.mul_apply, Fin.sum_univ_two, add_div,
      Real.sin_add, Real.cos_add, Complex.mul_re, Complex.mul_im] <;>
    first | (solve | ring)
          | linear_combination Real.sin (s/2) * Real.sin (t/2) * n.unit
          | linear_combination -Real.sin (s/2) * Real.sin (t/2) * n.unit

theorem curve_neg (n : Direction) (t : ℝ) : curve n (-t) = (curve n t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←curve_add, neg_add_cancel, curve_zero]

#print axioms curve_add
#print axioms curve_neg
end LQG.Kinematics.Graph.SpinAxis
