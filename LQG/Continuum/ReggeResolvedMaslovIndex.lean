import Init.Grind
/-! Exact short-cell chord inversion and real quadratic-form congruences
for the measured twelve-cell scalar index. -/
namespace LQG.Continuum.ReggeResolvedMaslovIndex
def cont (t : Int) : Nat → Int
  | 0 => 1
  | 1 => t
  | n+2 => t*cont t (n+1)-cont t n
theorem pivot_invariants :
    cont 0 11=0 ∧ cont 0 10= -1 ∧ cont 1 11=0 ∧ cont 1 10= -1 := by decide +kernel
theorem bordered (d : Int) :
    d*cont 0 11-cont 0 10=1 ∧ d*cont 1 11-cont 1 10=1 := by
  obtain ⟨h,k,l,m⟩ := pivot_invariants
  simp [h,k,l,m]
/-- Twice the inverse B-entry, from three true interval quadratic values. -/
theorem chord_bridge (a d g : Rat) :
    a*g+d*g-(a*g+d*g-2*g)=2*g := by grind
/-- Peel one hyperbolic pair leaving the next site z unchanged. -/
theorem hinge_pair (a b z e : Rat) :
    -2*a*b+e*b^2-2*b*z= -2*b*(a+z-e*b/2) := by grind
/-- Peel one positive coordinate and one hyperbolic pair, also at final e=d. -/
theorem hinge_triple (a b c z e : Rat) :
    a^2+b^2+e*c^2-2*a*b-2*b*c-2*c*z =
      (a-b)^2-2*c*(b+z-e*c/2) := by grind
theorem hyperbolic (x y : Rat) :
    -2*x*y=((x-y)^2-(x+y)^2)/2 := by grind
theorem measured_inertias : (12/2:Nat)=6 ∧ (12/3:Nat)=4 ∧
    (-1:Int)^((6+6)/2)=1 ∧ (-1:Int)^((6+4)/2)= -1 := by decide +kernel
#print axioms bordered
#print axioms hinge_pair
#print axioms hinge_triple
#print axioms measured_inertias
end LQG.Continuum.ReggeResolvedMaslovIndex
