import Init.Grind
namespace LQG.Continuum.EPRLReggeCompactNormalPhysics

theorem windowNormalization (A M : Rat) : A*M^4*(1/2:Rat)=A*M^4/2 := by grind
theorem flatAreaMean : ((1/2:Rat)+0)/2=1/4 := by decide +kernel

theorem triangleSlice (R u : Rat) : (R-u)-(-R)=2*R-u := by grind

end LQG.Continuum.EPRLReggeCompactNormalPhysics
