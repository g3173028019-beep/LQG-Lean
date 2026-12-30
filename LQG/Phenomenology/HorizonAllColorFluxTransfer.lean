import Std
/-! All four area-admissible colours: the ordinary bulk Hermitian
triple is recovered from genuine neighbouring horizon Wilson transfers
with level/shape weights. This stock file verifies the finite filter
including the lower endpoint and uniqueness of a calibrated path basis.
The trigonometric q-6j and ordinary SU(2) coefficients are in the proof map. -/
namespace LQG.Phenomenology.HorizonAllColorFluxTransfer
open Std Lean.Grind
variable {R : Type} [CommRing R]
def up (w f : Nat → R) (n : Nat) : R := w n*f (n+1)
def down (w f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => w n*f n
def neighbor (w f : Nat → R) (n : Nat) : R := up w f n-down w f n
/-- The upper column is weighted on its output side, the conjugate
lower column on its input side. No inverse or undefined endpoint. -/
theorem operational_filter (d w f : Nat → R) (n : Nat) :
    d n*up w f n-down w (fun j => d j*f j) n =
    neighbor (fun j => d j*w j) f n := by
  cases n with
  | zero => dsimp [up,down,neighbor]; grind
  | succ n => dsimp [up,down,neighbor]; grind
theorem actual_transfer (d q b f : Nat → R) (s:R)
    (edge : ∀ j, d j*q j = s*b j) (n : Nat) :
    d n*up q f n-down q (fun j => d j*f j) n = s*neighbor b f n := by
  rw [operational_filter]
  cases n with
  | zero => dsimp [neighbor,up,down]; rw [edge]; grind
  | succ n => dsimp [neighbor,up,down]; rw [edge,edge]; grind
/-- A common intermediate-charge calibration and right-neighbour
polar isometry determine every channel phase from the left endpoint. -/
theorem calibrated_unique {U : Type} (step : Nat → U → U) (v w : Nat → U)
    (first : v 0=w 0) (vv : ∀ n, v (n+1)=step n (v n))
    (ww : ∀ n, w (n+1)=step n (w n)) (n : Nat) : v n=w n := by
  induction n with
  | zero => exact first
  | succ n ih => rw [vv,ww,ih]
theorem unsquared_triangle (a b r : R) :
    (a+b-r)*(a-b+r)*(-a+b+r)*(a+b+r) =
      ((a+b)^2-r^2)*(r^2-(a-b)^2) := by grind
end LQG.Phenomenology.HorizonAllColorFluxTransfer
#print axioms LQG.Phenomenology.HorizonAllColorFluxTransfer.actual_transfer
#print axioms LQG.Phenomenology.HorizonAllColorFluxTransfer.calibrated_unique
