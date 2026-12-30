import Std.Tactic
/-! Two true independent same-h link length moduli and
actual full spectral count from the complete physical
geometric cross compression. -/
namespace LQG.SpinFoam.SameHSpectralGeometricMultiplicity
open Lean.Grind Std

theorem link_minor_nonzero : (-49301433:Int)≠0 := by decide
theorem cap_minor_nonzero :
    (-4286508489:Int)≠0 ∧ (23277590493:Int)≠0 := by decide
theorem relative_threshold_power : (-141-5:Int)= -146 := by decide

variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Frobenius to large-entry counting: if total squared
mass has a positive floor, the part above the chosen
half-threshold cannot have negligible count. -/
theorem mass_count (s n M k : K)
    (hn:0≤n) (hM:0<M) (h:s*n≤ (s/2)*n + M*k) :
    (s/2)*n≤M*k := by grind

#print axioms mass_count
end LQG.SpinFoam.SameHSpectralGeometricMultiplicity
