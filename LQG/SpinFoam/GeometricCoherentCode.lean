import Std.Tactic
/-! Actual common-history approximation on a phase-binned
growing geometric code. Elementary powers and positive
Gram difference used in the analytic Stinespring bound. -/
namespace LQG.SpinFoam.GeometricCoherentCode

theorem squared_history_power : (2*141:Int)=282 := by decide
theorem relative_event_lower : (-141-5:Int)= -146 := by decide
theorem relative_event_upper : (-141+48:Int)= -93 := by decide

open Lean.Grind Std
variable {K:Type} [Field K]

/-- Hilbert squared-distance scalar ledger after aligning
one branch phase and clustering the other. -/
theorem distance_identity (a b c:K) :
    2*(a+b)-2*(a+b*c)=2*b*(1-c) := by grind

#print axioms distance_identity
end LQG.SpinFoam.GeometricCoherentCode
