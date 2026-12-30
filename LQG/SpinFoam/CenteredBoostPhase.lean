import LQG.Continuum.BoostJetMoments
import LQG.SpinFoam.SmallBoostCoherence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Off the γ=0 slice, the rapid phase must be centered at the actual
magnetic beta expectation. Its variation, not its absolute value, controls
loss of coherence. Reuses the independently checked BoostJet polar law. -/
namespace LQG.SpinFoam.Magnetic
open Real LQG.Continuum.BoostJet
noncomputable section

def boostAngle(r:ℝ)(u:Polar):ℝ:=log (A r u)-log (A (-r) u)
def angularRate:ℝ:=2*(Real.exp 1)^2

theorem ordered_log_gap {m x y:ℝ}(m0:0 < m)(my:m ≤ y)(yx:y ≤ x):
    log x-log y ≤ (x-y)/m:=by
  have y0:=m0.trans_le my
  have x0:=y0.trans_le yx
  rw [←log_div x0.ne' y0.ne']
  calc log (x/y) ≤ x/y-1:=log_le_sub_one_of_pos (div_pos x0 y0)
       _ = (x-y)/y:=by field_simp
       _ ≤ (x-y)/m:=div_le_div_of_nonneg_left (sub_nonneg.mpr yx) m0 my

theorem absolute_log_gap {m x y:ℝ}(m0:0 < m)(mx:m ≤ x)(my:m ≤ y):
    |log x-log y| ≤ |x-y|/m:=by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (m0.trans_le my) h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered_log_gap m0 my h
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr (log_le_log (m0.trans_le mx) h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered_log_gap m0 mx h

theorem angle_floor {r:ℝ}(hr:0 ≤ r)(h1:r ≤ 1)(u:Polar):
    Real.exp (-1) ≤ A r u ∧ Real.exp (-1) ≤ A (-r) u:=by
  have lo:=u.property.1;have hi:=u.property.2
  have S:=sinh_nonneg_iff.mpr hr
  have E:=Real.exp_le_exp.mpr (neg_le_neg h1)
  have F:=Real.cosh_sub_sinh r
  unfold A;rw [cosh_neg,sinh_neg]
  constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ u.val+1) S,mul_nonneg (by linarith : 0 ≤ 1-u.val) S]

theorem small_sinh_bound {r:ℝ}(hr:0 ≤ r)(h1:r ≤ 1):sinh r ≤ Real.exp 1*r:=by
  have z:=add_one_le_exp (-2*r)
  have E:Real.exp (-r)=Real.exp r*Real.exp (-2*r):=by rw [←Real.exp_add];congr 1;ring
  rw [sinh_eq,E]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hr)
  nlinarith [mul_le_mul_of_nonneg_left z (Real.exp_pos r).le]

theorem centered_angle_lipschitz {r:ℝ}(hr:0 ≤ r)(h1:r ≤ 1)(u v:Polar):
    |boostAngle r u-boostAngle r v| ≤ angularRate*r*|u.val-v.val|:=by
  obtain ⟨u1,u2⟩:=angle_floor hr h1 u
  obtain ⟨v1,v2⟩:=angle_floor hr h1 v
  have Z:0 < Real.exp (-1):=Real.exp_pos _
  have W(s:ℝ): A s u-A s v=(u.val-v.val)*sinh s:=by unfold A;ring
  have p:=absolute_log_gap Z u1 v1
  have q:=absolute_log_gap Z u2 v2
  simp only [W,abs_mul,sinh_neg,abs_neg,abs_of_nonneg (sinh_nonneg_iff.mpr hr),Real.exp_neg,div_inv_eq_mul] at p q
  have a:=abs_sub_le (log (A r u)-log (A r v)) 0 (log (A (-r) u)-log (A (-r) v))
  simp only [sub_zero,zero_sub,abs_neg] at a
  unfold boostAngle;rw [show log (A r u)-log (A (-r) u)-(log (A r v)-log (A (-r) v))=
    (log (A r u)-log (A r v))-(log (A (-r) u)-log (A (-r) v)) by ring]
  apply a.trans ((add_le_add p q).trans _)
  have B:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (small_sinh_bound hr h1) (abs_nonneg (u.val-v.val))) (Real.exp_pos 1).le
  unfold angularRate;nlinarith

#print axioms centered_angle_lipschitz
end
end LQG.SpinFoam.Magnetic
