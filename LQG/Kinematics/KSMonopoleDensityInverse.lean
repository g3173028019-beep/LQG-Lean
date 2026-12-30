import Std.Tactic

/-! Exact finite algebra for the inverse magnetic-curvature problem
from the occupied, chiral angular Dirac zero-level density. -/
namespace LQG.Kinematics.KS.MonopoleDensityInverse
open Lean.Grind

def score {X : Type} (h : X → Int) : List X → Int
  | [] => 0
  | x::xs => h x + score h xs

/-- On distinct q-tuples having full support, a constant total score
forces the single-point score to be constant. The anchors are available
on any sphere, also on a discretization with at least q+1 sites. -/
theorem constant_from_distinct_tuples {X : Type} (h : X → Int)
    (q : Nat) (c : Int)
    (hc : ∀ xs : List X, xs.Nodup → xs.length=q+1 → score h xs=c)
    (ha : ∀ x y : X, ∃ zs : List X, zs.length=q ∧ zs.Nodup ∧ x∉zs ∧ y∉zs)
    (x y : X) : h x = h y := by
  obtain ⟨zs, hl, hn, hx, hy⟩ := ha x y
  have hp := hc (x::zs) (List.nodup_cons.mpr ⟨hx,hn⟩) (by simp [hl])
  have hq := hc (y::zs) (List.nodup_cons.mpr ⟨hy,hn⟩) (by simp [hl])
  simp only [score] at hp hq
  omega

/-- Numerator and denominator of the sphere's normalized lowest-level
Berezin response b_l. Natural subtraction implements the exact cutoff. -/
def num (q : Nat) : Nat → Nat
  | 0 => 1
  | l+1 => num q l * (q-1-l)

def den (q : Nat) : Nat → Nat
  | 0 => 1
  | l+1 => den q l * (q+1+l)

theorem den_pos (q l : Nat) : 0<den q l := by
  induction l with
  | zero => simp [den]
  | succ l ih =>
    change 0<den q l*(q+1+l)
    exact Nat.mul_pos ih (by omega)

theorem higher_correlation_le_dipole (q l : Nat) :
    num q (l+1)*(q+1) ≤ (q-1)*den q (l+1) := by
  induction l with
  | zero => simp [num,den]
  | succ l ih =>
    have step : q-1-(l+1) ≤ q+1+(l+1) := by omega
    have hh := Nat.mul_le_mul ih step
    change (num q (l+1)*(q-1-(l+1)))*(q+1) ≤
      (q-1)*(den q (l+1)*(q+1+(l+1)))
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

theorem cutoff (q : Nat) : num (q+1) (q+1) = 0 := by
  change num (q+1) q * (q+1-1-q) = 0
  rw [show q+1-1-q=0 by omega,Nat.mul_zero]

theorem above_cutoff (q d : Nat) : num (q+1) ((q+1)+d)=0 := by
  induction d with
  | zero => exact cutoff q
  | succ d ih =>
    change num (q+1) ((q+1)+d)*((q+1)-1-((q+1)+d))=0
    rw [ih,Nat.zero_mul]

/-- At charge three the monopole, dipole and quadrupole are different
channels, the remaining harmonics have identically zero Berezin factor. -/
theorem three_responses :
    num 3 1*2=den 3 1 ∧ num 3 2*10=den 3 2 ∧ num 3 3=0 := by decide

end LQG.Kinematics.KS.MonopoleDensityInverse
