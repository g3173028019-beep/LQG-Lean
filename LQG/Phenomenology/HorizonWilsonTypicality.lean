import Std
/-! A true spin-half spherical packet. Fusion paths start at the Weyl
wall and take ±1 steps. Every path used on the physical four-bundle
horizon is below the level; no q-deformation of the measured eigenvalue
is removed by this counting equality. -/
namespace LQG.Phenomenology.HorizonWilsonTypicality
open Std Lean.Grind
def unit (l : Nat) : Nat := if l=0 then 1 else 0
def transfer (v : Nat → Nat) : Nat → Nat
  | 0 => v 1
  | l+1 => v l + v (l+2)
def bare : Nat → Nat → Nat
  | 0 => unit
  | n+1 => transfer (bare n)
def capped (k : Nat) : Nat → Nat → Nat
  | 0 => unit
  | n+1 => fun l => if k<l then 0 else transfer (capped k n) l

theorem beyond (n l : Nat) (h : n<l) : bare n l=0 := by
  induction n generalizing l with
  | zero => simp [bare,unit,Nat.ne_of_gt h]
  | succ n ih =>
    cases l with
    | zero => omega
    | succ l =>
      change bare n l + bare n (l+2)=0
      rw [ih l (by omega),ih (l+2) (by omega)]

theorem above_wall (k n : Nat) (h : n≤k) : capped k n=bare n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hold : capped k n=bare n := ih (by omega)
    funext l
    change (if k<l then 0 else transfer (capped k n) l)=bare (n+1) l
    by_cases hl : k<l
    · rw [if_pos hl,beyond (n+1) l (by omega)]
    · rw [if_neg hl,hold];rfl

theorem eight_true_singlets : bare 8 0=14 := by decide

variable {R : Type} [CommRing R]
/-- Exchange symmetry of the *ordinary same-multiplicity* singlet
trace fixes its two-point constant c; contraction gives the exact
true-label Casimir average. Not an undeformed braid replacement. -/
theorem singlet_patch (m c q :R) (h:(4*m-1)*c= -3)
    (hq:q=3*m+m*(m-1)*c) : (4*m-1)*q=9*m^2 := by
  have hc : m*(m-1)*((4*m-1)*c) = m*(m-1)*(-3) := by rw [h]
  grind
end LQG.Phenomenology.HorizonWilsonTypicality
#print axioms LQG.Phenomenology.HorizonWilsonTypicality.above_wall
