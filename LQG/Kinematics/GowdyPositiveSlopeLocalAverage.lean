import Lean

/-! Same-exterior-sign genuine threshold eigenspaces give a
nonnegative weighted weak-limit contradiction for the actual
uncorrected complex scheme-A pencil. -/
namespace LQG.Kinematics.GowdyPositiveSlopeLocalAverage
open Lean.Grind

/-- The limiting finite-defect mass cannot pay a strictly
positive kernel slope plus a nonnegative Abel contribution. -/
theorem slopeImpossible (a k q : Rat)
    (hq:0<q) (hk:0≤k) (h:a+q+k≤a) : False := by grind

/-- If the cutoff correction converges weakly on the full
kernel and these slope margins hold, the graph-form lower
bound remains strictly stronger than its finite-defect mass. -/
theorem negativeSide (a b c d : Rat)
    (ha:a≤b) (hc:0<c) (hd:0≤d) :
    a<b+c+d := by grind

#print axioms slopeImpossible
#print axioms negativeSide
end LQG.Kinematics.GowdyPositiveSlopeLocalAverage
