import LQG.Kinematics.KSQSDFixedDefectLinearJetCost

/-! True three-total-ray ordinary QSD source, zero genuine AL
volume on the full history graph but nonzero E via the open spinor. -/
namespace LQG.Kinematics.KSQSDTrivalentZeroVolumeDriver
open Lean.Grind

/-- Equal small pair and stretched old third spin 2n; the
only two-dimensional open minus block has this exact Heron bond. -/
theorem stretchedBond (n : Rat) :
    ((2*n+1)^2-(2*n)^2)*(2*n)^2 =
        4*n^2*(4*n+1) := by grind

/-- The two actual open spin-half sectors are distinct even
on the ordinary equal-spin trivalent source. -/
theorem equalPairDifference (n : Rat) :
    n*(3*n+2)*(n+1)^2 -
        (n+1)*(3*n+1)*n^2 =
      n*(n+1)*(4*n+2) := by grind

/-- q~j^6 at fixed eta*j; a conservative raw ordinary
five-power active cost is smaller than the zero-volume driver sum. -/
theorem resourcePowers :
    ((-1:Int)+6=5) ∧ ((-1:Int)+2*6=11) ∧
    ((2*5:Int)-1-11 = -2) := by decide +kernel

#print axioms stretchedBond
#print axioms equalPairDifference
end LQG.Kinematics.KSQSDTrivalentZeroVolumeDriver
