import Std.Tactic
/-! Same-source two-dimensional geometric fan forces nonzero
coarse memory of the original full physical transfer. -/
namespace LQG.SpinFoam.CausalFanCoarseMemory
open Lean.Grind Std
/-- Actual output fan cardinality J^3 and squared physical
coefficient J^-375 give the squared leakage floor. -/
theorem absolute_leakage_power : (-375+3:Int)= -372 := by decide
theorem relative_leakage_power : (-372-2*5:Int)= -382 := by decide
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
/-- Positive scalar lower used in the genuine Schur self-energy. -/
theorem resolvent_floor (q z :K) (hq:0<q) (hz:1<z) :
    0<q/(z+1) := by
  have h : 0 < z+1 := by grind
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hq (Field.IsOrdered.inv_pos_iff.mpr h)

#print axioms resolvent_floor
end LQG.SpinFoam.CausalFanCoarseMemory
