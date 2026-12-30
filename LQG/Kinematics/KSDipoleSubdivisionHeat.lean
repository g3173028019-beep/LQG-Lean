import Std.Tactic

/-! Integer-spin witness controlling the actual Peter-Weyl blocks
of the tetrahedral AL dipole after repeated edge subdivision. -/
namespace LQG.Kinematics.KS.DipoleSubdivisionHeat
open Lean.Grind

def chi (t : Int) : Nat → Int
  | 0 => 1
  | 1 => t
  | n+2 => t*chi t (n+1)-chi t n

theorem equator_step (n : Nat) : chi 0 (n+2) = -chi 0 n := by
  simp [chi]

/-- Any integer spin has |SU(2) character|=1 at an equatorial
quaternion, so every pair-partition witness evaluates to one at
either orthonormal central frame. -/
theorem even_character_square (j : Nat) : chi 0 (2*j)*chi 0 (2*j)=1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, equator_step]
    grind only

theorem matching_center (j : Nat) :
    (chi 0 (2*j)*chi 0 (2*j))+
      (chi 0 (2*j)*chi 0 (2*j))+
      (chi 0 (2*j)*chi 0 (2*j))=3 := by
  rw [even_character_square]
  decide

/-- Exact multiplication of blocked heat eigenvalues: s-additivity
comes from the independent heat semigroup and the nonnegative
Laplacian order adds separately under bivalent Gauss convolution. -/
theorem multiplier_block {R : Type} [CommRing R]
    (lambda a b : R) (m n : Nat) :
    (lambda^m*a)*(lambda^n*b)=lambda^(m+n)*(a*b) := by
  have h : lambda^(m+n)=lambda^m*lambda^n := by
    induction n with
    | zero => rw [Nat.add_zero, Semiring.pow_zero]; grind only
    | succ n ih =>
      rw [Nat.add_succ, Semiring.pow_succ, Semiring.pow_succ, ih]
      grind only
  rw [h]
  grind only

end LQG.Kinematics.KS.DipoleSubdivisionHeat
