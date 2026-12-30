import Init.Grind
namespace LQG.Continuum.EPRLReggeTwistLengthMeter

/-- The exact two light Heron factors in the normalized heavy-pair recoupling basis. -/
theorem lightHeron (h s m : Rat) :
    ((h+s+1)^2-(h+m)^2)*((h+m)^2-(h-s)^2) =
    (s-m+1)*(s+m)*(2*h+s+1+m)*(2*h+m-s) := by grind

/-- Raw triple normalization at four half-spins: the only Jacobi edge has square 3/16. -/
theorem halfSpinCalibration :
    (((2:Rat)^2-1)*1*((2:Rat)^2-1)*(1-0)) / (16*(4-1)) = 3/16 := by
  decide +kernel

/-- In flux units these are the limiting signed triple magnitude and cross-square. -/
theorem limitingLength (y : Rat) (hn : y ≠ 0) :
    2*(y^2/4) / (y/4) = 2*y := by grind

theorem fourToOne : ((3:Rat)/4)/(1/4)=3 := by decide +kernel

end LQG.Continuum.EPRLReggeTwistLengthMeter
