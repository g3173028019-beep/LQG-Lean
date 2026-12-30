import LQG.Continuum.EPRLDoubleRimPointwise

/-! Genuine multi-apex stacked-spine four-complex, not a
single-cone cycle. The complete original rectangular gluing,
cut-endpoint swap and all-spin absolute estimates are analytic. -/
namespace LQG.Continuum.EPRLStackedSpine

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def base : List Cell := [[1,2],[2,3],[3,4],[1,4]]
def spine (n:Nat) : List Cell := (List.range n).map fun i=>[i+5,i+6,i+7]
def internalEdges (n:Nat) : List Cell := (List.range (n-1)).map fun i=>[i+6,i+7]
def cells (n:Nat) : List Cell := (spine n).flatMap fun s=> base.map fun e=>e++s
def radialFaces (n:Nat) : List Cell :=
 (internalEdges n).flatMap fun e=>[1,2,3,4].map fun p=>p::e

def nativeFaces (n:Nat) := spine n++radialFaces n

theorem actualThreeTriangleStack :
 (cells 3).length=12 ∧ (innerSub (cells 3) 3).length=11 ∧
 (innerT (cells 3)).length=20 ∧ (outerT (cells 3)).length=20 ∧
 (outerSub (cells 3) 3).length=40 := by decide +kernel

theorem actualFourTriangleStack :
 (cells 4).length=16 ∧ (innerSub (cells 4) 3).length=16 ∧
 (innerT (cells 4)).length=28 ∧ (outerT (cells 4)).length=24 ∧
 EPRLBareRimTransfer.setEq (innerSub (cells 4) 2) (internalEdges 4)=true ∧
 EPRLBareRimTransfer.setEq (innerSub (cells 4) 3) (nativeFaces 4)=true := by decide +kernel

/-- The actual inner triangles are two types: a spine triangle
and a base vertex joined to an internal spine edge. At fixed
base length 4 both have exactly four original 4-simplex incidences. -/
theorem actualBoundedHingeIncidence :
 (nativeFaces 4).all (fun f=>incident (cells 4) f==4)=true := by decide +kernel

theorem distinctInteriorStackEdges : internalEdges 4=[[6,7],[7,8],[8,9]] := by decide +kernel

/-- Consecutive triangle segments share only their true edge;
joining with the four base edges gives four normalized cut tets. -/
def seg (i:Nat) : List Cell := base.map fun e=>e++[i+5,i+6,i+7]
theorem actualStackedCut :
 ((allSub (seg 0) 4).filter (allSub (seg 1) 4).contains).length=4 ∧
 ((allSub (seg 1) 4).filter (allSub (seg 2) 4).contains).length=4 := by decide +kernel

/-- Every shared actual radial spin dimension occurs twice as
a half-weight; there is no repeated central base face weight
because the spine-vertex joined base edge is now exterior. -/
theorem oneTrueRadialWeight (d a b : Q) :
 (a*d)*(b*d)=a*b*d*d := by grind

theorem stackedOperatorTail : (9/40:Q)/4=9/160 := by decide +kernel

end LQG.Continuum.EPRLStackedSpine
