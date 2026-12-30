import Init.Grind
namespace LQG.Continuum.EPRLReggeFullLowArea

/-- Squared outer face areas of the four actual hinge neighbors. -/
theorem outerAreaSquares :
  (17/64:Rat)<5/18 ∧ (5/18:Rat)<13/36 ∧ (13/36:Rat)<25/64 := by decide +kernel

theorem separatingNodes (a b x d : Rat) (hab : a+2*d<b) (ha : x<a+d) :
    x+d<b := by grind

theorem removalTelescopes (a b c : Rat) : (b-a)+(c-b)=c-a := by grind

theorem spinWeightSum (H : Nat) :
  (H+1)^2=H^2+2*H+1 := by grind

end LQG.Continuum.EPRLReggeFullLowArea
