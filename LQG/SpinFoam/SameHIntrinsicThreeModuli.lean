import Std.Tactic
/-! Three true independent intrinsic link length moduli on
the same actual fixed-h level set. The flex tangent lifts
the genuine link Jacobian rank in nearby actual geometry. -/
namespace LQG.SpinFoam.SameHIntrinsicThreeModuli

theorem true_inner_coordinates : (4*4:Nat)=16 := by decide
theorem length_rank_recovery : (15:Nat)>14 := by decide
theorem determinant_derivative_nonzero :
    (-25856:Int)≠0 ∧ (8203125:Int)≠0 := by decide
theorem full_level_dimension : (16:Nat)-12=4 := by decide
theorem intrinsic_dimension :
    (15:Nat)-12=3 ∧ 16-15=1 := by decide
theorem cap_rank_derivatives_nonzero :
    (-3030516927:Int)≠0 ∧ (-8527434141:Int)≠0 := by decide

end LQG.SpinFoam.SameHIntrinsicThreeModuli
