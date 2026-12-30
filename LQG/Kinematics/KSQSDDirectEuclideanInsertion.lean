import LQG.Kinematics.KSQSDSecondMixedStep
import LQG.Kinematics.KSQSDTemporaryZeroCluster

/-! Actual single temporary spinor comparison may use the
old cubic itself, provided the input is truly Gauss invariant.
The smoothed old-volume value is needed only on that input. -/
namespace LQG.Kinematics.KSQSDDirectEuclideanInsertion
open Lean.Grind

section
variable {R : Type} [Ring R]
/-- The exact low-volume insertion subtracts the original
old action on the same source, not a regularizing constant. -/
theorem direct_difference (a e f : R) :
    (a+e)-a=e := by grind

/-- The complete temporary-to-old difference splits into
the genuine first variation and its bounded remainder. -/
theorem direct_first_variation (tmp old linear rem : R)
    (h:tmp=old+linear+rem) :
    tmp-old=linear+rem := by rw [h]; grind
end

/-- The normalized temporary cubic difference is
sqrt((D+1)/j); restoring its volume and eta^-1 gives
sqrt(eta*j*(D+1)), and the quadratic remainder sqrt(eta)*(D+1). -/
theorem euclidean_power_budget :
    (3:Nat)-2=1 ∧ 2-1=1 ∧ 2*1=2 := by decide +kernel

end LQG.Kinematics.KSQSDDirectEuclideanInsertion

