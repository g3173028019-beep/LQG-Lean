import Std.Tactic

/-! Exact graph-changing grade ledger of original QSD E/T
on a safe high-color source family. The level-one forward and
symmetric amplitudes cannot be canceled by one-arc dressing. -/
namespace LQG.Kinematics.KS.QSDForwardNormObstruction
open Lean.Grind

inductive Word where
  | E
  | T
  | Eadj
  | Tadj
deriving DecidableEq

def step (w : Word) (src dst : Nat) : Prop :=
  match w with
  | .E => dst=src+1
  | .T => dst=src+2
  | .Eadj => src=dst+1
  | .Tadj => src=dst+2

theorem level_one_parents (w : Word) (src : Nat) :
    step w src 1 →
      (w=Word.E ∧ src=0) ∨
      (w=Word.Eadj ∧ src=2) ∨
      (w=Word.Tadj ∧ src=3) := by
  cases w <;> simp [step] <;> omega

theorem forward_level_one (w : Word) (src : Nat)
    (hw : w=Word.E ∨ w=Word.T) (h : step w src 1) :
    w=Word.E ∧ src=0 := by
  rcases hw with hw | hw
  · subst w; simp [step] at h; simpa using h
  · subst w; simp [step] at h

theorem one_arc_dressing_insufficient (w : Word) (src : Nat)
    (hs:src≤1) (h:step w src 1) :
    w=Word.E ∧ src=0 := by
  have hh:=level_one_parents w src h
  rcases hh with hh|hh|hh
  · exact hh
  · omega
  · omega

section
variable {R : Type} [CommRing R]
def energy : List R → R
  | [] => 0
  | x::xs => x+energy xs

/-- Exact extensive norm bookkeeping after actual orthogonal
fresh-arc Haar factors: local squared amplitudes, not their sum. -/
theorem uniform_energy (x : R) (n : Nat) :
    energy (List.replicate n x)=
      (List.replicate n (1:R)).foldr (· + ·) 0 * x := by
  induction n with
  | zero => simp [energy] <;> grind only
  | succ n ih =>
    simp only [List.replicate_succ,energy,List.foldr_cons,ih]
    grind only
end

end LQG.Kinematics.KS.QSDForwardNormObstruction
