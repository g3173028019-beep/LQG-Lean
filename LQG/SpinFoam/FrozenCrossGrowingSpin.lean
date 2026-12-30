import Std.Tactic
/-! Saturated true four-leg Lorentz rigging and a joint growing-low
spin (power submacro) crossed frozen-seam result. This leaf audits
the exact weak-cut graph and elementary saturation coefficient
algebra; noncompact estimates are in the companion. -/
namespace LQG.SpinFoam.FrozenCrossGrowingSpin
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]

/-- For p=(cosh r+i gamma sinh r)^-1, the geometric pole sum
uses exactly 1-|p|²=(1+gamma²)*sinh² r*|p|². -/
theorem pole_denominator (g sh ch:K) (h:ch^2-sh^2=1):
    ch^2+g^2*sh^2-1=(1+g^2)*sh^2 := by grind only

/-- Tenth-weight units: the actual two high-root spokes have been
weakened to 2/5; the seven physical low links retain weight one. -/
def weakEdges : List (Nat × Nat × Nat) :=
  [(0,1,4),(0,2,4),(0,3,10),(0,4,10),(1,3,10),(1,4,10),
   (2,3,10),(2,4,10),(3,4,10)]

def cut (s:Nat):Nat :=
  weakEdges.foldl (fun n (e:Nat × Nat × Nat) =>
    if s.testBit e.1 != s.testBit e.2.1 then n+e.2.2 else n) 0

theorem weak_all_cuts : ((List.range 30).map (fun s=>cut (s+1))).all
    (fun w=>24≤w)=true := by decide

theorem weak_root_site : cut 2=24 ∧ cut 4=24 := by decide

theorem geometric_floor_powers :
    (-4-2*6:Int) = -16 ∧ 2*(-16)=-32 := by decide

#print axioms pole_denominator
#print axioms weak_all_cuts
end LQG.SpinFoam.FrozenCrossGrowingSpin
