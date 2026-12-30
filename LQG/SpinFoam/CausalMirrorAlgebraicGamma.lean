import Std.Tactic
/-! Exact finite phase-function nonproportionality guards.
Analytic algebraic-function and Gelfond-Schneider argument
recorded in the companion. -/
namespace LQG.SpinFoam.CausalMirrorAlgebraicGamma

theorem quadratic_fields_distinct :
    (2261:Nat)≠2814 ∧ 2261≠104286 ∧ 2261≠69 ∧
      2814≠104286 ∧ 2814≠69 ∧ 104286≠69 := by decide

theorem all_masks :
    (1516+1334+1226+20:Nat)=4096 := by decide

theorem all_ordinary_mixed : (20-2:Nat)=18 := by decide

end LQG.SpinFoam.CausalMirrorAlgebraicGamma
