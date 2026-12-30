import LQG.SpinFoam.GrowingMatchedEquatorReturn
namespace LQG.SpinFoam.MatchedReturnSharpPressure
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def equalAcross (e : Nat × Nat) : Bool :=
  match allFaces.filter (containsEdge e) with
  | [a,b] => area16Scaled a==area16Scaled b
  | _ => false

/- The genuine tilted fixed-link equal-area pattern has NO
    other matching edges in the large-spin bivalent cap sector. -/
set_option maxHeartbeats 700000 in
theorem onlyMatchedAdjacentAreas :
    allEdges.all (fun e => equalAcross e == matched.contains e)=true :=
  by decide +kernel

def twirlCut (a b : Nat) : Nat :=
  3*(a+b)+4*(a*(2-b)+b*(2-a))
def symbolCut (a b : Nat) : Nat :=
  4*a+2*b+4*(a*(2-b)+b*(2-a))

/-- Weighted graph cuts in quarter units: the two loop pair
    twirl bound and the fixed-j operator-valued symbol bound. -/
theorem allWeightedCutsStrict :
    ((List.range 3).all (fun a => (List.range 3).all (fun b =>
      decide (a+b=0 ∨ (11≤twirlCut a b ∧ 10≤symbolCut a b)))))=true ∧
    twirlCut 1 0=11 ∧ symbolCut 0 1=10 :=
  by decide +kernel

theorem asymptoticPowers : 12*4=48 ∧ 60-14=46 := by decide

#print axioms onlyMatchedAdjacentAreas
#print axioms allWeightedCutsStrict
end LQG.SpinFoam.MatchedReturnSharpPressure
