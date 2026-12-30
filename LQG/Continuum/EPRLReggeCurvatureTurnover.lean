import Init.Grind
namespace LQG.Continuum.EPRLReggeCurvatureTurnover

theorem actualPathVariance : ((1/4:Rat)*(1/2))/(1/4+1/2)=1/6 := by decide +kernel

theorem actualPathSeparation (q u v : Rat) :
  (q-u/3)-(q-v/3)=(v-u)/3 := by grind

theorem rayCosine :
  ((3/4:Rat)*(-3/4)+1)/((3/4)^2+1)=7/25 := by decide +kernel

theorem turnoverAtCoincidence : (1+(4/3:Rat)^2)/6=25/54 := by decide +kernel

theorem twoMarkScale : (425/3145728:Rat)*(7/25)*(25/54)=
  (2975/169869312:Rat) := by decide +kernel

theorem splitIntensities (a b x : Rat) : a*x+b*x=(a+b)*x := by grind

end LQG.Continuum.EPRLReggeCurvatureTurnover
