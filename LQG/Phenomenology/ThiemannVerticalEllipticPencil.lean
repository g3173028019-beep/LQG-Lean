import Std
namespace LQG.Phenomenology.ThiemannVerticalEllipticPencil
open Std Lean.Grind
def pencil (g e v : Rat) := g*v*(1-v)-e*(g+v)^2

theorem full_weak_form (g e v z dz : Rat) :
    4*g*v*(1-v)*dz^2+g*z^2-e*(2*(g+v)*dz+z)^2 =
    4*pencil g e v*dz^2+(g+e)*z^2-2*e*(z^2+2*(g+v)*z*dz) := by
  unfold pencil
  grind

theorem source_discriminant (g e v : Rat) :
    4*(g+e)*pencil g e v = g^2*(1-4*(1+g)*e) -
    (2*(g+e)*v-g*(1-2*e))^2 := by
  unfold pencil
  grind

def num : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)^2 * num n
def den : Nat → Nat
  | 0 => 1
  | n+1 => 4*(n+1)^2 * den n

theorem weighted_step (n : Nat) :
    4*(n+1)*num (n+1) = 4*(n+1)^2*(4*n*num n) + 4*(n+1)*num n := by
  simp only [num]
  grind

theorem all_regular_rows (n : Nat) : den (n+1) ≤ 4*(n+1)*num (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      den (n+2) = 4*(n+2)^2*den (n+1) := rfl
      _ ≤ 4*(n+2)^2*(4*(n+1)*num (n+1)) := Nat.mul_le_mul_left _ ih
      _ ≤ 4*(n+2)*num (n+2) := by
        have h : n+2 = (n+1)+1 := by omega
        rw [h, weighted_step (n+1)]
        exact Nat.le_add_right _ _
end LQG.Phenomenology.ThiemannVerticalEllipticPencil
#print axioms LQG.Phenomenology.ThiemannVerticalEllipticPencil.all_regular_rows
#print axioms LQG.Phenomenology.ThiemannVerticalEllipticPencil.source_discriminant
