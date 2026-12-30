import Std
namespace LQG.Canonical.MasterQSDWeylPacking
open Lean.Grind Std
variable {F : Type} [Field F]
/-- Each pair is (positive marker weight μ, squared outgoing row norm t). -/
def mass : List (F×F) → F | [] => 0 | p::xs => p.1+mass xs
def second : List (F×F) → F | [] => 0 | p::xs => p.1*p.2+2*p.1*mass xs+second xs
def intrinsic : List (F×F) → F | [] => 0 | p::xs => p.1*(p.2-p.1)+intrinsic xs
def slack (d : F) : List (F×F) → F | [] => 0 | p::xs => p.1*(d-p.2)+p.1^2+slack d xs
theorem centered (xs : List (F×F)) : second xs-(mass xs)^2=intrinsic xs := by
 induction xs with
 | nil => dsimp [second,mass,intrinsic]; grind
 | cons p xs ih => simp only [second,mass,intrinsic]; grind
theorem residual (a : F) (xs : List (F×F)) : second xs-2*a*mass xs+a^2=intrinsic xs+(mass xs-a)^2 := by
 rw [←centered xs]; grind
theorem upper_certificate (d : F) (xs : List (F×F)) : d*mass xs-intrinsic xs=slack d xs := by
 induction xs with
 | nil => dsimp [mass,intrinsic,slack]; grind
 | cons p xs ih => simp only [mass,intrinsic,slack]; grind
#print axioms centered
#print axioms residual
#print axioms upper_certificate
end LQG.Canonical.MasterQSDWeylPacking
