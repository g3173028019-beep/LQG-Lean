import Init.Grind
namespace LQG.Continuum.EPRLReggeCurvatureAreaStability

/-- Sharp numerator of the marked null current, independent of the quantum chart. -/
theorem endpointCurrent : (1/512:Rat)/4=1/2048 := by decide +kernel

theorem areaSourcePower (w n k : Rat) (hw : w*n^2=k) :
  w*n^3 = k*n := by grind

theorem packetErrors (a b c d : Rat) : (a-b)+(b-c)+(c-d)=a-d := by grind

end LQG.Continuum.EPRLReggeCurvatureAreaStability
