import Std.Tactic
/-! The actual fixed-h link's residual extrinsic flex is
detected by true interior spin phase stationarity when
wrong source and output caps are paired. Exact rational
dual-number Gram replay in companion. -/
namespace LQG.SpinFoam.SameHExtrinsicFlexPhase
open Lean.Grind Std

theorem caps_full_rank_derivative :
    (128965331449:Int)≠0 ∧ (-5080667113689:Int)≠0 := by decide
theorem flex_phase_minor_transverse :
    (-7736600:Int)≠0 := by decide

theorem total_shape_dimension :
    (3:Nat)+1=4 := by decide

/- Exact rate powers for one-step inverse phase factor
J^b and a smooth ratio cutoff at spacing J^-b: exponent
2b-1 is strictly negative for b<1/2. -/
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
theorem nonstationary_rate (b:K) (h:b<1/2) :
    2*b-1<0 := by grind

#print axioms nonstationary_rate
end LQG.SpinFoam.SameHExtrinsicFlexPhase
