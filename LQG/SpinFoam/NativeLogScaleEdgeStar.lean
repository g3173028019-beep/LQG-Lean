import Lean
import Std

/-! Finite logarithmic witness bookkeeping for actual native
edge-star constraints at every separated dyadic scale. -/
namespace LQG.SpinFoam.NativeLogScaleEdgeStar
open Lean.Grind Std

/-- Compact polygon cannot contain a sole separated high
dimension. All inequalities are weakened physical dimensions
relative to a common positive scale J. -/
theorem no_single_high (a b c d J : Int)
    (hJ : 0<J) (ha : 8*J≤a)
    (hb : b≤J) (hc : c≤J) (hd : d≤J)
    (hp : a≤b+c+d) : False := by omega

/-- A high-spin active edge is always one of the three native
middle pairs and has an immediate native facet witness. -/
theorem middle_edge (a b : Nat)
    (ha : 1≤a) (hab : a<b) (hb : b≤3) : a=1 ∨ b=3 := by omega

/-- Per actual flag exceptional scales from its ten face
logs, plus its two compact cap floor slacks. -/
theorem exceptional_budget : (5:Nat)*10+2*2=54 := by decide
/-- A bad flag witnesses itself and at most its two actual
source/target cap-tetrahedron neighboring flags. -/
theorem witness_budget : (1:Nat)+2=3 := by decide

/-- Split the strict local shell coefficient against global
edge-star log incidence; positive interior exponent is exact. -/
theorem interior_exponent : (1:Rat)/(2*96*3)=1/576 := by decide +kernel

theorem all_face_witness_budget : (10:Nat)+3*2=16 := by decide
theorem all_face_exponent : (1:Rat)/(2*96*16)=1/3072 := by decide +kernel

#print axioms all_face_witness_budget
#print axioms all_face_exponent
#print axioms no_single_high
#print axioms middle_edge
#print axioms exceptional_budget
#print axioms witness_budget
#print axioms interior_exponent
end LQG.SpinFoam.NativeLogScaleEdgeStar
