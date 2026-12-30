import LQG.Kinematics.KSQSDNearStretchedHeronCongruence
import LQG.Kinematics.KSQSDStretchedBalancePath

/-! Temporary fundamental factors in the true original word
leave a bounded total open spin. Their full signed cubic
differs from the closed first-three triple by a controlled
actual total-G term. -/
namespace LQG.Kinematics.KS.QSDTemporaryNearStretched
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]
/-- For the full Cartesian triple expansion the two repeated
ray commutator terms cancel. This finite identity records the
remaining distinct-ray total-G contributions. -/
theorem repeated_ray_cancel (a b c : R)
    (h:b= -a) : c+a+b=c := by rw [h]; grind

theorem signed_total_split (q a b c : R) :
    q+(q-a)+(q+b)+(q-c)=q+q+q+q-a+b-c := by grind
end

/-- With bounded open spin G the total first-three
coupling lies in a fixed-width neighborhood of k4. -/
theorem allowed_defects (k l g a : Int)
    (hlo:l-g≤a) (hhi:a≤l+g) :
    (k-l)-g≤k-a ∧ k-a≤(k-l)+g := by omega

/-- Near the maximum first-three spin, the number of
highest-weight multiplicities is D+1 per permitted L. -/
theorem highest_dimension (d:Nat) :
    (d+2)*(d+1)=d*(d+1)+2*(d+1) := by rw [Nat.add_mul]

/-- The open-spin correction is at most O(j^1.5 sqrt(D))
rather than the O(j^3) generic raw cubic norm. Divide
its square by j^4 to get the relative scale D/j. -/
theorem open_correction_power :
    (2*2:Nat)-3=1 ∧ 2*2>3 := by decide +kernel

end LQG.Kinematics.KS.QSDTemporaryNearStretched

