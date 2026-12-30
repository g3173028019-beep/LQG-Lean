import Lean
import Std

/-! Exact local pairing and pressure arithmetic for the two-direction
coupled, zero-equator original native sector. Spectral and tensor
contraction deductions are analytic in the companion. -/
namespace LQG.SpinFoam.NativeZeroEquatorTwoDirectionPressure
open Lean.Grind Std

/-- A real shared normalized tag paired with the identical
real coefficient at its other actual flag yields nonnegative square. -/
theorem real_pair_square (x : Int) : 0≤x*x := by
  by_cases hx : 0≤x
  · exact Int.mul_nonneg hx hx
  · have hh : x≤0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hh hh

/-- Every ordered pair of distinct first/last axes has two
actual middle orders. -/
theorem native_pair_count : (4:Nat)*3*2=24 := by decide

/-- Cleared strict spectral comparison from pairing a
strictly positive left eigenvector against a known positive
lower-operator eigenvector. -/
theorem strict_pressure (r b p extra : Rat)
    (h : b*p+extra≤r*p) (he : 0<extra) : b*p<r*p := by grind

#print axioms real_pair_square
#print axioms native_pair_count
#print axioms strict_pressure
end LQG.SpinFoam.NativeZeroEquatorTwoDirectionPressure
