import Init.Grind
namespace LQG.Continuum.EPRLReggeGeometricHingeShapeBridge

theorem longitudinalBoostDeterminant (a b h : Rat) :
  (a+h)*(b+h)-h^2=a*b+h*(a+b) := by grind

theorem separatingFirstFace :
  (1/2:Rat)^2<17/64 ∧ (51/100:Rat)^2<17/64 := by decide +kernel

theorem oneSpinExponent : (142-3:Nat)=139 := by decide
theorem wholeBandExponent : (142-5:Nat)=137 := by decide

end LQG.Continuum.EPRLReggeGeometricHingeShapeBridge
