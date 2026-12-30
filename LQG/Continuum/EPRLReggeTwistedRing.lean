import Init.Grind
namespace LQG.Continuum.EPRLReggeTwistedRing

/-- Exact numerator of four-valent Euclidean closure after adding the true small face. -/
theorem closureNorm (a s c : Rat) :
    a^2+2*a*s*c+s^2=(a+s*c)^2+s^2*(1-c^2) := by grind

theorem fourBoostTelescope (a b c d : Rat) :
    (b-a)+(c-b)+(d-c)+(a-d)=0 := by grind

theorem mismatchRatio : (3/4:Rat)/(1/4)=3 := by decide +kernel

theorem adjacentDirectedSigns :
  ((-1:Int)*1, (1:Int)*(-1), (1:Int)*(-1), (-1:Int)*1)=(-1,-1,-1,-1) := by decide

end LQG.Continuum.EPRLReggeTwistedRing
