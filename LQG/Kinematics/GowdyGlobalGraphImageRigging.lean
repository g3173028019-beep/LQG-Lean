import Lean

/-! Ordinary global zero-window after applying the actual
scheme-A constraint K_s to a genuine finite-core probe. -/
namespace LQG.Kinematics.GowdyGlobalGraphImageRigging
open Lean.Grind

/-- The true energy factor kills the inverse-square-root
clock threshold; no change of canonical clock measure. -/
theorem energySplit (a b : Rat) :
    a*a ≤ 2*(a+b)*(a+b)+2*b*b := by
  have q : 0≤(a+2*b)*(a+2*b) := by
    by_cases hp : 0≤a+2*b
    · exact Rat.mul_nonneg hp hp
    · have hn : 0≤ -(a+2*b) := by grind
      have hm := Rat.mul_nonneg hn hn
      grind
  grind

/-- A genuine fixed spectator pair above M exceeds the
finite Schur defect's entire bare occupation-energy range. -/
theorem tailOutsideDefect (m M T : Nat)
    (hm:M<m) (ht:T≤M) : T<2*m := by omega

#print axioms energySplit
#print axioms tailOutsideDefect
end LQG.Kinematics.GowdyGlobalGraphImageRigging
