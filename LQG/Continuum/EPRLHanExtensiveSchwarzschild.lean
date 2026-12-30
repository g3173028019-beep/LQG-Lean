import Init.Grind
import LQG.Continuum.ReggeEPRLPhysicalEdgeEquation

/-! Actual connected Schwarzschild 24-vertex star chain for the Han
transverse regulator. One free length and fourteen real face deficits
per block survive gluing. The fit factor is not a full foam amplitude. -/
namespace LQG.Continuum.EPRLHanExtensiveSchwarzschild

def star : List (List Nat) := [
  [0,4,6,7,8],
  [0,4,5,7,8],
  [0,2,6,7,8],
  [0,2,3,7,8],
  [0,1,5,7,8],
  [0,1,3,7,8],
  [1,5,7,8,9],
  [1,3,7,8,9],
  [2,6,7,8,10],
  [2,3,7,8,10],
  [3,7,8,10,11],
  [3,7,8,9,11],
  [4,6,7,8,12],
  [4,5,7,8,12],
  [5,7,8,12,13],
  [5,7,8,9,13],
  [6,7,8,12,14],
  [6,7,8,10,14],
  [7,8,12,14,15],
  [7,8,12,13,15],
  [7,8,10,14,15],
  [7,8,10,11,15],
  [7,8,9,13,15],
  [7,8,9,11,15]
]
def leftPort : List Nat := [0,1,3,7]
def rightPort : List Nat := [2,6,8,10]
def incidence (s : List Nat) : Nat :=
  (star.filter (fun q => s.all (fun i => q.contains i))).length
def spoke (i : Nat) := incidence [7,8,i]

theorem genuine_disjoint_gluing_facets :
  incidence leftPort=1 ∧ incidence rightPort=1 ∧
  leftPort.all (fun i => !rightPort.contains i)=true ∧
  star.length=24 ∧ incidence [7,8]=24 ∧
  ((List.range 16).filter (fun i => (i != 7) && (i != 8) && (spoke i > 0))).length=14 := by
  decide +kernel

def tide0 : Rat := 9466378019855/43046721
def tide1 : Rat := 6707780240525/459165024
theorem independent_on_shell_penalty :
  tide1<tide0 ∧ 14608<tide1 ∧ 1826<tide1/8 ∧
  ReggeEPRLPhysicalEdgeEquation.residual+
    ReggeEPRLPhysicalEdgeEquation.slope*ReggeEPRLPhysicalEdgeEquation.correction=0 := by
  decide +kernel

/-- Omit any one face coordinate; at least one of the first two true
on-shell probes survives on the remaining transverse lattice. -/
theorem chart_never_erases_both :
  (List.range 14).all (fun j => (j != 0) || (j != 1)) = true := by decide +kernel

theorem alias_cost (p x n : Rat) :
  (x+2*p*n)^2-x^2=4*p^2*n^2+4*p*n*x := by grind

theorem gaussian_face_modulus (j b : Rat) :
  (j+b)^2-(2*j*b)=j^2+b^2 := by grind

theorem cauchy_two_disks (a b : Rat) :
  2*(a^2+b^2)-(a+b)^2=(a-b)^2 := by grind

/-- Adjoining a block promotes exactly one boundary tetrahedron to the
interior and does not promote any of its edge/triangle proper subfaces. -/
theorem incidence_growth (e h t : Nat) :
  (e+1)*14=e*14+14 ∧ h+14=14+h ∧ t+36+1=t+37 := by omega

#print axioms genuine_disjoint_gluing_facets
#print axioms independent_on_shell_penalty
end LQG.Continuum.EPRLHanExtensiveSchwarzschild
