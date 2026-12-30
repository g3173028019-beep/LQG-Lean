import LQG.Canonical.ChangingSpinBareWidth
import LQG.Canonical.SingleLoopGapWindow
namespace LQG.Canonical.SeedContrast
noncomputable section
open LQG.Canonical.ChangingSpinTree LQG.Canonical.SingleLoop.FullForm
theorem euclidean_return (β g:ℝ) :
  (energy β (wave (b 0)) - 3/4*(lam β)^2) - ‖err g (d g)‖^2=2 := by
  rw [trial,actual_width];ring
theorem matched_diagonal (β:ℝ) :
  energy β (wave (b 0))-‖column (lam β) []‖^2=2 := by
  have h:=actual_width (lam β) 0
  simp only [err,Complex.ofReal_zero,zero_smul,sub_zero] at h
  rw [trial,h];unfold d;rw [mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤3/4)];ring
#print axioms euclidean_return
#print axioms matched_diagonal
end
end LQG.Canonical.SeedContrast
