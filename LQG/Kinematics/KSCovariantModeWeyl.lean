import Std.Tactic

/-! Exact finite-mode Weyl phase and physical link/face scaling for
the reduced growing-graph Coulomb-normal packet. -/
namespace LQG.Kinematics.KS.CovariantModeWeyl
open Lean.Grind
variable {R : Type} [CommRing R]

def inner : List (R × R) → R
  | [] => 0
  | (a,b)::xs => a*b+inner xs

def scaledPairs (h : R) (xs : List (R × R)) : List (R × R) :=
  xs.map (fun (a,b)=>(h*a,h^2*b))

theorem actual_link_face_pairing (h : R) (xs : List (R × R)) :
    inner (scaledPairs h xs)=h^3*inner xs := by
  induction xs with
  | nil => simp [scaledPairs,inner] <;> grind only
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    simp only [scaledPairs,List.map_cons,inner] at *
    rw [ih]
    grind only

/-- Use doubled phase to avoid halves. The actual one-mode Weyl
operator is exp(i u(q+v/2)) followed by translation by v. -/
def phase2 (u v q : R) := 2*u*q+u*v

theorem exact_weyl_product (u v a b q : R) :
    phase2 u v q+phase2 a b (q+v)=
      phase2 (u+a) (v+b) q+(v*a-u*b) := by
  simp only [phase2]
  grind only

theorem exact_weyl_commutator (u v a b q : R) :
    phase2 u v q+phase2 a b (q+v)-
    (phase2 a b q+phase2 u v (q+b))=2*(v*a-u*b) := by
  simp only [phase2]
  grind only

end LQG.Kinematics.KS.CovariantModeWeyl
