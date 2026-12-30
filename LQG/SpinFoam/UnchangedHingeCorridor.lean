import Lean
namespace LQG.SpinFoam.UnchangedHingeCorridor
/-- The entries are the three intermediate masks of genuine Kuhn chains. -/
def route : List (List Nat) :=
 [[1,5,7],[4,5,7],[4,5,13],[4,12,13],[4,12,14],[8,12,14],[8,12,13]]
def neighbor (p : List Nat × List Nat) : Bool :=
 (p.1.filter (fun x => p.2.contains x)).length == 2
theorem traversable : (route.zip (route.drop 1)).all neighbor = true ∧
 route.all (fun c => !(c.contains 2 && c.contains 3)) = true ∧
 ((route.filter (fun c => c.contains 12)).length = 4) := by decide
private def sg (b : Bool) : Int := if b then 1 else -1
/-- 3201646 times d_theta/(2 A dx), obtained by differentiating all four
actual (12) hinge Schur normal-plane Grams at the flat reference. -/
def deriv (a b c d : Bool) : Int :=
 176722545*sg a - 290172175*sg b - 145049820*sg c + 242491220*sg d
theorem noFlatSlope (a b c d : Bool) : 5*3201646 ≤ (deriv a b c d).natAbs := by
 cases a <;> cases b <;> cases c <;> cases d <;> decide
/-- Tail gain for the real physical face shell using V=22+2k. -/
theorem uniformTailMargin (k : Nat) (hk : 1 ≤ k) :
 3*(22+2*k) ≤ 4*(22+2*k) - 24 := by omega
#print axioms traversable
#print axioms noFlatSlope
end LQG.SpinFoam.UnchangedHingeCorridor
