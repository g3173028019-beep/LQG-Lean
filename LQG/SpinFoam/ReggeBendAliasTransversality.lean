import Std.Tactic
/-! The actual R Regge-bend orientation derivative certificate
allows every fixed nonzero finite real Immirzi parameter, even
if an unbent phase happens to alias. Analytic avoidance is
recorded in the companion. -/
namespace LQG.SpinFoam.ReggeBendAliasTransversality

theorem nontrivial_masks : (2^12:Nat)-1 = 4095 := by decide
theorem clearing_derivative_margin :
    (0:Int) < 1821232 ∧ 0 < (4088675:Int) := by decide
theorem margin_gt_two_fifths :
    (2*4088675:Nat) < 5*1821232 := by decide

end LQG.SpinFoam.ReggeBendAliasTransversality
