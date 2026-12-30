import Lean

namespace LQG.SpinFoam.VacuumAdjacentBranch
open Lean.Grind
variable {K : Type} [CommRing K]
def br (u v : K × K) : K := u.1*v.2-u.2*v.1
/-- At a balanced vertex the two nonaxial spinors have opposite transverse directions. Clearing the nonzero common bracket avoids chart divisions. -/
theorem north_insertion (t cf sf cg sg : K) :
    br (1,0) (cf,t*sf) * br (1,0) (cg,-t*sg) * (cf*sg+sf*cg) =
    br (cf,t*sf) (cg,-t*sg) * (t*sf*sg) := by
  simp only [br]; grind only

theorem south_insertion (t cf sf cg sg : K) :
    t * br (0,1) (cf,t*sf) * br (0,1) (cg,-t*sg) * (cf*sg+sf*cg) =
    -(br (cf,t*sf) (cg,-t*sg)) * cf*cg := by
  simp only [br]; grind only

theorem bracket_den (t cf sf cg sg : K) :
    br (cf,t*sf) (cg,-t*sg)= -t*(cf*sg+sf*cg) := by
  simp only [br]; grind only

theorem two_neighbour_inverse_numerators (L R X Y : K) :
    (L*X+R*Y)-R*(X+Y)=(L-R)*X ∧ L*(X+Y)-(L*X+R*Y)=(L-R)*Y := by
  constructor <;> grind only
/-- q is the unit complex ratio of the two meridian phases; mirror replaces q by q⁻¹. Difference vanishes precisely on the real meridians when denominators exist. -/
theorem mirror_determinant (q iq m : K) (h : q*iq=1) :
    q*(m*q-m*iq)=m*(q^2-1) := by grind only

#print axioms north_insertion
#print axioms south_insertion
#print axioms two_neighbour_inverse_numerators
end LQG.SpinFoam.VacuumAdjacentBranch
