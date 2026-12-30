import Std.Tactic

/-! Actual finite periodic line filter and Gaussian ratio identities
for the growing TT-projected AL observable construction. -/
namespace LQG.Kinematics.KS.TTALSharpBridge
open Lean.Grind
variable {R : Type} [CommRing R]

def geo (z : R) : Nat → R
  | 0 => 0
  | n+1 => geo z n+z^n

theorem geometric_telescope (z : R) (n : Nat) :
    (z-1)*geo z n=z^n-1 := by
  induction n with
  | zero => simp [geo,Semiring.pow_zero] <;> grind only
  | succ n ih =>
    simp only [geo,Semiring.pow_succ]
    calc
      (z-1)*(geo z n+z^n) =
          (z-1)*geo z n+(z-1)*z^n := by grind only
      _ = z^n*z-1 := by rw [ih]; grind only

theorem exact_nonzero_mode_selection {F : Type} [Field F]
    (z : F) (n : Nat) (hroot : z^n=1) (hne:z≠1) :
    (z-1)*geo z n=0 := by
  rw [geometric_telescope,hroot]
  grind only

/-- The exponent of the connected Gaussian Weyl ratio for two
commuting readouts retains just their mixed covariance. -/
theorem connected_exponent (t s v w c : R) :
    (t^2*v+s^2*w+2*t*s*c)-t^2*v-s^2*w=2*t*s*c := by
  grind only

end LQG.Kinematics.KS.TTALSharpBridge
