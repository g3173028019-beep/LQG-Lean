import Std.Tactic

/-! Exact cell action of one physical signed winding on the positive
relational-volume branch. The coefficient in a cell is an arbitrary
amplitude; the fibre is L²(0,a) in the analytic realization. -/
namespace LQG.Kinematics.KS.KasnerWinding
open Lean.Grind
variable {R : Type} [CommRing R]
def forward (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => f n
def backward (f : Nat → R) (n : Nat) := f (n+1)
def edge (f : Nat → R) : Nat → R
  | 0 => f 0
  | _+1 => 0
def twiceCos (f : Nat → R) (n : Nat) := forward f n+backward f n

theorem first_order (f : Nat → R) (n : Nat) : backward (forward f) n=f n := rfl
theorem reverse_order (f : Nat → R) (n : Nat) : forward (backward f) n=f n-edge f n := by
  cases n <;> dsimp [forward,backward,edge] <;> grind

/-- 4 times the cosine POVM second moment minus 4 times the square
of its first moment is exactly the bottom physical volume cell. -/
theorem cosine_noise (f : Nat → R) (n : Nat) :
    2*f n+forward (forward f) n+backward (backward f) n-
      twiceCos (twiceCos f) n=edge f n := by
  cases n with
  | zero => dsimp [twiceCos,forward,backward,edge]; grind
  | succ n =>
    cases n <;> dsimp [twiceCos,forward,backward,edge] <;> grind

/-- The signed complex winding's real and imaginary pieces cease to
commute used as first-moment operators. Clear the factor 2i. -/
def twiceISin (f : Nat → R) (n : Nat) := forward f n-backward f n
theorem winding_components (f : Nat → R) (n : Nat) :
    twiceCos (twiceISin f) n-twiceISin (twiceCos f) n=2*edge f n := by
  cases n with
  | zero => dsimp [twiceCos,twiceISin,forward,backward,edge]; grind
  | succ n =>
    cases n <;> dsimp [twiceCos,twiceISin,forward,backward,edge] <;> grind

end LQG.Kinematics.KS.KasnerWinding
