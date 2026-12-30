import LQG.Canonical.SU2Plaquette

/-! Signed curvature extraction and the gauge-invariant Wilson loop are not
the same measurement: at π×π the full fundamental holonomy is a nontrivial
central element even though all Lie-algebra projections are zero. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis Matrix
noncomputable section

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def wilsonTrace (U : SU2) : ℝ := U.val.trace.re

theorem xy_wilson (s t : ℝ) : wilsonTrace (face nx ny s t) =
    2 - 4 * (Real.sin (s/2))^2 * (Real.sin (t/2))^2 := by
  have hs := Real.sin_sq_add_cos_sq (s/2)
  have ht := Real.sin_sq_add_cos_sq (t/2)
  simp only [wilsonTrace, face, Submonoid.coe_mul, curve, nx, ny, pairMat, spinA, spinB,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val,
    Matrix.of_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, neg_div, Real.sin_neg, Real.cos_neg]
  linear_combination 2*(Real.cos (t/2)^2+Real.sin (t/2)^2)*hs + 2*ht

theorem central_face : (face nx ny Real.pi Real.pi).val = -(1 : M2) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [face,curve,nx,ny,pairMat,spinA,spinB,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im,neg_div]

theorem central_invisible (n : Direction) : projection n (face nx ny Real.pi Real.pi)=0 := by
  rw [projection,central_face,Matrix.mul_neg,mul_one, Matrix.trace_neg,generator_traceless]
  simp

theorem central_not_flat :
    face nx ny Real.pi Real.pi ≠ 1 ∧ wilsonTrace (face nx ny Real.pi Real.pi) = -2 := by
  have hw : wilsonTrace (face nx ny Real.pi Real.pi) = -2 := by
    rw [xy_wilson]; norm_num
  refine ⟨?_,hw⟩
  intro h
  rw [h] at hw
  norm_num [wilsonTrace,Matrix.trace,Fin.sum_univ_two] at hw

#print axioms xy_wilson
#print axioms central_invisible
#print axioms central_not_flat
end
end LQG.Canonical.Plaquette
