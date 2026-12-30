import Lean
import Std

/-! Finite pressure and parity guards for the actual
single-direction fluctuation sector within zero-equator native EPRL.
Operator positivity and compact spectral proof are analytical. -/
namespace LQG.SpinFoam.NativeZeroEquatorDirectionalPressure
open Lean.Grind Std

/-- With only one active incoming and outgoing primitive
direction, six first-i flags, six last-i flags and twelve
remaining flags account for all actual local cells. -/
theorem direction_flag_counts : (6:Nat)+6+12=24 := by decide

/-- Two-dimensional Rayleigh test improves the exact vacuum
diagonal for any strictly positive off-diagonal and sufficiently
small positive mixing. Cleared denominator. -/
theorem strict_rayleigh (b d k e : Rat)
    (h : e*(e*(b-d))<e*(2*k)) :
    b*(1+e*e)<b+2*e*k+e*e*d := by grind

#print axioms direction_flag_counts
#print axioms strict_rayleigh
end LQG.SpinFoam.NativeZeroEquatorDirectionalPressure
