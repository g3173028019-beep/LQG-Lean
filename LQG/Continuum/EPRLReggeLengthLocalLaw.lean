import Init.Grind
namespace LQG.Continuum.EPRLReggeLengthLocalLaw

/-- One heavy-light pair's two Heron factors in the actual AB length basis. -/
theorem heavyLightHeron (J h m : Rat) :
    ((J+h+1)^2-(J+m)^2)*((J+m)^2-(J-h)^2) =
    (h-m+1)*(h+m)*(2*J+h+1+m)*(2*J+m-h) := by grind

/-- Dot-product Casimir in the intermediate spin J+m. -/
theorem magneticPair (J h m : Rat) :
    ((J+m)*(J+m+1)-J*(J+1)-h*(h+1))/2 =
      J*m+(m*(m+1)-h*(h+1))/2 := by grind

theorem centralGrasp : (2:Rat)*(1/2)^2=1/2 := by decide +kernel

end LQG.Continuum.EPRLReggeLengthLocalLaw
