import Std.Tactic

/-! Finite neutral CAR-pair readout and the exact multiplicity
of anomalous Hankel coefficients in exterior geon wave packets. -/
namespace LQG.Kinematics.KS.GeonSpinPacketWindow
open Lean.Grind

variable {R : Type} [CommRing R]

/-- The two Hartle--Hawking-like spin structures differ by the
relative sign between vacuum and a *neutral* particle-antiparticle pair. -/
theorem neutral_pair_contrast (u v : R) :
    (u+v)^2-(u-v)^2=4*u*v := by grind only

/-- An occupation-only test cannot see that sign. -/
theorem single_arm (u v : R) : u^2+(-v)^2=u^2+v^2 := by grind only

def pref (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref f n+f n

theorem pref_add (f g : Nat → Nat) (n : Nat) :
    pref (fun i => f i+g i) n=pref f n+pref g n := by
  induction n with
  | zero => simp [pref]
  | succ n ih => simp only [pref,ih]; omega

def hankelSquare (a : Nat → Nat) (s n : Nat) : Nat :=
  pref (fun i => pref (fun j => a (s+i+j)) n) n

/-- Frobenius-square accounting on a square of packet indices: a
new terminal row and column see the *same* Fourier coefficients. -/
theorem new_row_and_col (a : Nat → Nat) (s n : Nat) :
    hankelSquare a s (n+1)=hankelSquare a s n+
      2*pref (fun i => a (s+n+i)) n+a (s+n+n) := by
  change pref (fun i => pref (fun j => a (s+i+j)) n+a (s+i+n)) n+
    (pref (fun j => a (s+n+j)) n+a (s+n+n)) =
    pref (fun i => pref (fun j => a (s+i+j)) n) n+
    2*pref (fun i => a (s+n+i)) n+a (s+n+n)
  have hc : (fun i : Nat => a (s+i+n))=(fun i => a (s+n+i)) := by
    funext i
    congr 1
    omega
  rw [pref_add,hc]
  omega

/-- A uniform row budget controls the variance numerator on any
finite block, without falsely assuming independent packet readouts. -/
theorem row_budget (f : Nat → Nat) (n m : Nat)
    (h : ∀ i, i<n → f i≤m) : pref f n≤n*m := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [pref,Nat.succ_mul]
    omega

end LQG.Kinematics.KS.GeonSpinPacketWindow
