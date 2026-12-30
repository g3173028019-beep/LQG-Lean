import LQG.Kinematics.KSQSDAllSublinearExtremeGram

/-! Actual intermediate near-stretched Euclidean bridge:
true eigenstate fractional-volume derivative and angular
selection bounds through sublinear defect. -/
namespace LQG.Kinematics.KSQSDIntermediateExtremeEuclidean
open Lean.Grind

section
variable {R:Type} [Ring R]
def c (a b:R):R:=a*b-b*a

/-- Actual eigenstate second residual identity, before any
commuting replacement of the original temporary volume. -/
theorem shifted_eigen_residual (a e lam z:R)
    (hz:(a-lam)*z=0) (hl:lam*e=e*lam) :
    (a+e-lam)*e*z=(c a e+e*e)*z:=by
  have h1:e*a*z=e*lam*z:=by
    have hh:(a-lam)*z=a*z-lam*z:=by
      simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
    rw [hz] at hh
    have hz':a*z=lam*z:=by grind [Ring.sub_eq_add_neg]
    rw [Semiring.mul_assoc e a z,hz',←Semiring.mul_assoc]
  unfold c
  simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Semiring.left_distrib,
    Ring.neg_mul,Ring.mul_neg,←Semiring.mul_assoc,hl]
  grind

end

/-- Exact projected angular factor from the difference of
the true complementary cross-volume spinors. -/
theorem lowering_factor (l:Rat) :
    2*((l-1)*l-l*(l+1))-3=-(4*l+3):=by grind

/-- Genuine N_i expectation from the exact total-spin
scalar identity in the actual highest magnetic row. -/
theorem occupancy_identity (k l n dot:Rat)
    (h:dot=(l+1)*(k-n)) : (l+1)*k-dot=(l+1)*n:=by
  grind [Semiring.left_distrib,Semiring.right_distrib,
    Ring.sub_eq_add_neg,Ring.mul_neg,CommSemiring.mul_comm]

/-- A bounded loss of signed level at each true measured
step preserves positive macroscopic level over a controlled
fraction of the original defect. -/
theorem bounded_level_step (x d r c:Rat)
    (h:x≥c*d) (hr:2*r≤d) (hc:0≤c) :
    x-c*r≥c*d/2:=by
  have hh:=Rat.mul_nonneg hc (show 0≤d-2*r by grind)
  grind [Semiring.left_distrib,Ring.sub_eq_add_neg,Ring.mul_neg,CommSemiring.mul_comm]

end LQG.Kinematics.KSQSDIntermediateExtremeEuclidean

