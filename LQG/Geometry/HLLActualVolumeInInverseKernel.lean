import Lean

/-! Positive actual AL volume in the physical signed inverse-volume
kernel of a four-spin-one cubical Gauss node. The accompanying exact
weighted-polynomial replay evaluates both readings of (2.64).
This target checks the functional-calculus error and volume probabilities. -/
namespace LQG.Geometry.HLLActualVolumeInInverseKernel

theorem spectralSquare :
    (192:Nat)^2 * 180 + 960^2 * 9 = 768*12*9*180 := by decide +kernel

theorem interpolationTail :
    (52:Nat)*3001^12*10^13 < 10^58 := by decide +kernel

theorem fullRowError :
    (6:Nat)*3*3^2*4*4*14*1000 < 10^8 := by decide +kernel

theorem componentRowError :
    (6:Nat)*3*5^2*8*4*14*400 < 10^8 := by decide +kernel

theorem determinantMargin :
    (192:Nat)+960 < 3*400 ∧ 3+880<887 ∧ 3+1500<1557 := by decide +kernel

/-- Clear the common squared norm and Q² eigenvalue to certify an actual
positive-volume readout probability. -/
theorem fullVolumeProbability :
    (10:Nat)*880^2 > 12*560*768 := by decide +kernel

theorem componentVolumeProbability :
    (10:Nat)*1500^2 > 3*12*741*768 := by decide +kernel

end LQG.Geometry.HLLActualVolumeInInverseKernel
