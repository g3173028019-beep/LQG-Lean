import Std

/- A certified incidence marginal for the true 48-cell edge-bisected
   Lorentzian complex. The analytic boundary transport input and the stronger
   72-patch optimization are independently replayable in the companion notes.
   The finite identity audited here does not prove a spin-foam integral. -/
namespace LQG.SpinFoam.RefinedCompactSupport

def tets : List (List Nat) := [[0,1,3,7],[15,1,3,7],[0,1,3,11],[15,1,3,11],[0,1,5,7],[15,1,5,7],[0,1,5,13],[15,1,5,13],[0,1,9,11],[15,1,9,11],[0,1,9,13],[15,1,9,13],[0,2,3,7],[15,2,3,7],[0,2,3,11],[15,2,3,11],[0,2,6,7],[15,2,6,7],[0,2,6,14],[15,2,6,14],[0,2,10,11],[15,2,10,11],[0,2,10,14],[15,2,10,14],[0,4,5,7],[15,4,5,7],[0,4,5,13],[15,4,5,13],[0,4,6,7],[15,4,6,7],[0,4,6,14],[15,4,6,14],[0,4,12,13],[15,4,12,13],[0,4,12,14],[15,4,12,14],[0,8,9,11],[15,8,9,11],[0,8,9,13],[15,8,9,13],[0,8,10,11],[15,8,10,11],[0,8,10,14],[15,8,10,14],[0,8,12,13],[15,8,12,13],[0,8,12,14],[15,8,12,14]]
def observedTriangles : List (List Nat) := [[1,3,11],[1,5,7],[1,5,13],[2,3,11],[2,6,7],[2,10,14],[4,6,7],[4,12,13],[4,12,14],[8,9,11],[8,9,13],[8,10,14]]
def inPatch (t c : List Nat) : Bool :=
  decide (2 ≤ (t.filter (fun v => c.contains v)).length)
def hits (c : List Nat) : Nat :=
  (observedTriangles.filter (fun t => inPatch t c)).length
def incidence : Nat :=
  ((tets.map hits).foldl (·+·) 0)

theorem counts : tets.length = 48 ∧ observedTriangles.length = 12 := by decide
theorem load : tets.all (fun c => hits c == 2) = true := by decide
theorem incidenceExact : incidence = 96 := by decide
theorem eachHasEightCells :
    observedTriangles.all (fun t => (tets.filter (inPatch t)).length == 8) = true := by decide
theorem capacityLowerBound (k : Nat) (h : 12 ≤ 2*k) : 6 ≤ k := by omega
end LQG.SpinFoam.RefinedCompactSupport
