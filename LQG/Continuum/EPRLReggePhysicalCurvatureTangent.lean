import Init.Grind
namespace LQG.Continuum.EPRLReggePhysicalCurvatureTangent

def q (k : Rat) : Rat := 1/32+2*k
def coef (D k : Rat) : Rat := 25/48*(D^2-(q k)^2)

theorem universalDirection (D E k l : Rat) :
  coef D k-coef D l=coef E k-coef E l := by unfold coef; grind

theorem tripleElimination (D a b c : Rat) :
  ((q b)^2-(q a)^2)*(coef D c-coef D a) =
  ((q c)^2-(q a)^2)*(coef D b-coef D a) := by unfold coef; grind

theorem boundaryEndDrift :
  coef (-1/21) 0-coef (-1/21) (1/512)=425/3145728 := by decide +kernel

theorem relativeModeCancels (j k : Rat) : j*k+k*(-j)=0 := by grind

end LQG.Continuum.EPRLReggePhysicalCurvatureTangent
