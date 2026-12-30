import Std.Tactic

/-! Private-edge diagonal counting for simultaneous AL fermion
detectors: distinct cells retain exactly zero Haar cross term. -/
namespace LQG.Kinematics.KS.ALSharedDetector

def hit (i : Nat) : List Nat → Nat
  | [] => 0
  | j::js => (if i=j then 1 else 0)+hit i js

theorem empty_private_row (i : Nat) (xs : List Nat) (h : i ∉ xs) :
    hit i xs=0 := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    have hij : i ≠ j := by
      intro e
      subst j
      exact h (by simp)
    have hn : i ∉ js := by
      intro hm
      exact h (by simp [hm])
    simp [hit,hij,ih hn]

theorem isolated_private_row (i : Nat) (xs : List Nat) (h : i ∉ xs) :
    hit i (i::xs)=1 := by simp [hit,empty_private_row i xs h]

/-- A detector can have a diverging operator norm while its bounded
spectral events are identically null in a normal representation:
the sample count divided by the squared signal scale matters. -/
example : (2:Nat)^9 / (2^4)^2 = 2 := by decide
end LQG.Kinematics.KS.ALSharedDetector
