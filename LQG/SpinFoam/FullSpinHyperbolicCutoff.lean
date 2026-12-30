import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Cleared log-budget and physical-incidence constants used to strengthen
   the actual all-spin transfer tail, rank growth, and joint normalized
   depth estimate. The weighted Schur and spectral proof is analytic. -/
namespace LQG.SpinFoam.FullSpinHyperbolicCutoff
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def countEdge (e : Nat × Nat) : Nat :=
  (allFaces.filter (containsEdge e)).length
def countVertex (x : Nat) : Nat :=
  (allFaces.filter (fun t => t.1==x || t.2.1==x || t.2.2==x)).length

set_option maxHeartbeats 1200000 in
theorem physicalIncidences :
    allFaces.length=24 ∧ allEdges.length=36 ∧ nodes.length=14 ∧
    allEdges.all (fun e => countEdge e==2)=true ∧
    nodes.all (fun x => decide (countVertex x>=4))=true ∧
    nodes.all (fun x => countVertex x==degree x)=true := by decide +kernel

theorem localThreeBudget (u x y z : Nat)
    (hx : x<=u) (hy : y<=u) (hz : z<=u) : x+y+z<=3*u := by omega

theorem budgetDenominators :
    24*3=72 ∧ 2*36=72 ∧ 4*18=72 ∧ 2*12=24 ∧
    36+14=50 ∧ 36+24=60 := by decide

theorem countingAndNormalization :
    36*5+60=240 ∧
    68+5=73 ∧ 74-73=1 ∧
    36*73+60=2688 ∧ 2*18=36 ∧ 36+1=37 := by decide

#print axioms physicalIncidences
end LQG.SpinFoam.FullSpinHyperbolicCutoff
