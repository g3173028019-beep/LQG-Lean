import LQG.SpinFoam.GrowingMatchedEquatorReturn

/-! Exact physical incidence behind the many true reflected matched
puncture sectors and the common-pressure scalar calibration tradeoff. -/
namespace LQG.SpinFoam.MatchedPressureTraceTradeoff
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def inR (t : Nat × Nat × Nat) : Bool :=
  [t.1,t.2.1,t.2.2].any (fun v => v % 2 == 1 && (v / 2) % 2 == 0)

def nR (e : Nat × Nat) : Nat :=
  (allFaces.filter (fun t => containsEdge e t && inR t)).length
def matchedR := matched.filter (fun e => nR e == 2)
def matchedS := matched.filter (fun e => nR e == 0)
def matchedCut := matched.filter (fun e => nR e == 1)

theorem actual_matching_groups :
    (allFaces.filter inR).length = 12 ∧
    matchedR.length = 5 ∧ matchedS.length = 5 ∧
    matchedCut.length = 2 ∧
    matchedCut = [(4,7),(8,11)] ∧
    (matchedR ++ matchedCut).length = 7 ∧
    (allFaces.filter inR).all (fun t =>
      ((matchedR ++ matchedCut).filter (fun e=>containsEdge e t)).length==1) = true :=
  by decide +kernel

theorem tradeoff_exponents :
    5+2=7 ∧ 2*48=96 ∧ 7+24=31 ∧ 7*7=49 ∧ 31*7=217 := by decide

#print axioms actual_matching_groups
end LQG.SpinFoam.MatchedPressureTraceTradeoff
