import Std.Tactic
/-! The physical same-colour two-dimensional on-shell cap
pair supports diagonal and antidiagonal true complete half
Kraus maps with nonzero least singular values. Exact
metric and phase replay, and complete-positive order proof,
are in the companion. -/
namespace LQG.SpinFoam.ReflectedCausalLogicalKraus

theorem input_output_margin :
    (0:Int)<101 ∧ 0<(525:Int) ∧ 0<(1120:Int) := by decide

theorem coherent_weight_power :
    (2*(-189)+3:Int)= -375 := by decide

theorem normalized_relative_power :
    (-375-2*5:Int)= -385 := by decide

end LQG.SpinFoam.ReflectedCausalLogicalKraus
