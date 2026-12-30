import Std

/- Physical one-contour boundary support on the full link and scaling checks.
   Positivity and asymptotics of the true simplex kernels are external to
   this finite core. -/
namespace LQG.SpinFoam.UnmarkedStripWilsonTail
def faces : List (List Nat) := [[1,3,7],[1,3,11],[1,5,7],[1,5,13],[1,9,11],[1,9,13],[2,3,7],[2,3,11],[2,6,7],[2,6,14],[2,10,11],[2,10,14],[4,5,7],[4,5,13],[4,6,7],[4,6,14],[4,12,13],[4,12,14],[8,9,11],[8,9,13],[8,10,11],[8,10,14],[8,12,13],[8,12,14]]
def edges : List (Nat × Nat) := [(1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(2,3),(2,6),(2,7),(2,10),(2,11),(2,14),(3,7),(3,11),(4,5),(4,6),(4,7),(4,12),(4,13),(4,14),(5,7),(5,13),(6,7),(6,14),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(9,11),(9,13),(10,11),(10,14),(12,13),(12,14)]
def nodes : List Nat := (List.range 14).map (·+1)
def crossed (v : Nat) (p : Nat × Nat) : Bool := (p.1 == v) || (p.2 == v)
def val (v : Nat) : Nat := (edges.filter (crossed v)).length
def mixed (v : Nat) : Nat := (faces.filter (fun t => t.contains v)).length
theorem cover : nodes.all (fun v => mixed v == val v) = true := by decide
theorem types :
    (nodes.filter (fun v => val v == 4)).length = 6 ∧
    (nodes.filter (fun v => val v == 6)).length = 8 := by decide
def probTail (k : Int) : Int := 3-4*k
def lowPower (k : Int) : Int := 28+4*k-5*(24-k)
theorem physicalMoments :
    probTail 4 = -13 ∧ probTail 6 = -21 ∧ lowPower 4 = -56 ∧ lowPower 6 = -38 := by decide
theorem fixedRowDiagonalGain (k : Int) (h : k=4 ∨ k=6) :
    2-5*k < -4*k := by omega
end LQG.SpinFoam.UnmarkedStripWilsonTail
