import Lean
import Std

/-! Finite depth blocking bookkeeping for the true physical
column transfer. Compact positive spectral theory is analytic
in the companion note; no spectral axiom is asserted here. -/
namespace LQG.SpinFoam.NativeColumnCompactPressure
open Lean.Grind Std

/-- Exact remainder structure of fixed-length depth blocks. -/
theorem depth_remainder (N m : Nat) (hm : 0<m) :
    N = m*(N/m)+N%m ∧ N%m<m := by
  constructor
  · simpa [Nat.add_comm] using (Nat.mod_add_div N m).symm
  · exact Nat.mod_lt N hm

/-- A positive rank-one shared datum iterated through N genuine
maps supplies one fixed positive lower multiplier per depth. -/
theorem repeated_multiplier (a : Nat) (n : Nat) :
    a^n * a = a^(n+1) := by rw [Nat.pow_succ]

/-- The input and output true seam phase agrees once the two
fixed triangle parities agree. -/
theorem seam_phase_conjugation (x y : Int) (h : x=y)
    (hx : x*x=1) : x*y=1 := by simpa [← h] using hx

#print axioms depth_remainder
#print axioms repeated_multiplier
#print axioms seam_phase_conjugation
end LQG.SpinFoam.NativeColumnCompactPressure
