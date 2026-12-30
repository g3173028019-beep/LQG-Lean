import Init.Grind
/-! Marked tensor components and screen trace/Weyl split for the
genuinely spacelike Regge hinge in its null-rotation limit. -/
namespace LQG.Continuum.ReggeNullMeridianEinsteinCurrent

theorem labHyperbolicNumerators (d : Rat) :
  (1+d^2)^2-(1-d^2)^2=4*d^2 := by grind

theorem markedFluxExcess (a s c : Rat) (h : c^2-s^2=1) :
  (a*s*c)^2-(a*s^2)^2=a^2*s^2 := by grind

theorem screenTracelessPart (r : Rat) :
  (r-r/2)+(-r/2)=0 ∧ (r-r/2)-(-r/2)=r := by
  constructor <;> grind

theorem properTriangleMoment : (1/2+1/6+1/6:Rat)=5/6 := by decide +kernel
theorem integratedEnergyConvention (k : Rat) : (k/2)*(1/2)=k/4 := by grind

end LQG.Continuum.ReggeNullMeridianEinsteinCurrent
