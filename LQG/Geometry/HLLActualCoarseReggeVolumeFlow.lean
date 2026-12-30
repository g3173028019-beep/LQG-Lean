import Lean

/-! Finite algebra for the original HLL coarse disphenoid curvature
flow. The physical-root, Gauss coherent and propagation estimates are
analytical, as stated in the companion note. -/
namespace LQG.Geometry.HLLActualCoarseReggeVolumeFlow

/-- Twice the three normalized face-Gram entries at launch. -/
def u : Int := -1
def v : Int := 0
def w : Int := -1

theorem closure : u+v+w = -2 := by decide

/-- Eight times the determinant of the unit three-normal Gram. -/
theorem gramDeterminant : 8+2*u*v*w-2*(u*u+v*v+w*w)=4 := by decide

/-- Four times the signed Poisson row (1+u)(v-w) and cyclic
companions, in the normalized variables. -/
theorem launchVelocity :
    (2+u)*(v-w)=1 ∧ (2+v)*(w-u)=0 ∧ (2+w)*(u-v) = -1 := by decide

/-- The physical barycentric edge of colors 2 and 3 is incident on
six tetrahedra (three edges of the triangle times two endpoints). -/
theorem hingeIncidence : 3*2 = (6:Nat) := by decide

/-- A shared triangular face sees one edge of each of the three
opposite-pair classes. This finite enumeration uses the face colors. -/
def edgeType (i j : Nat) : Nat :=
  if (i=0 ∧ j=1) ∨ (i=2 ∧ j=3) then 0
  else if (i=0 ∧ j=2) ∨ (i=1 ∧ j=3) then 1 else 2

theorem faceTypes :
    [edgeType 0 1, edgeType 0 2, edgeType 1 2] = [0,1,2] ∧
    [edgeType 0 1, edgeType 0 3, edgeType 1 3] = [0,2,1] ∧
    [edgeType 0 2, edgeType 0 3, edgeType 2 3] = [1,2,0] ∧
    [edgeType 1 2, edgeType 1 3, edgeType 2 3] = [2,1,0] := by decide

end LQG.Geometry.HLLActualCoarseReggeVolumeFlow
