import Init.Grind
namespace LQG.Continuum.EPRLReggeCurvatureSignal

def opening (D t : Rat) : Rat := 25/48*(D^2-t)
def q (k : Rat) : Rat := 1/32+2*k

theorem markedGrid :
  (q (1/1024))^2-(q 0)^2=(33/262144:Rat) ∧
  (q (1/512))^2-(q (1/1024))^2=(35/262144:Rat) := by decide +kernel

theorem affineAnnihilator (base a b : Rat) :
  68*(a+b*(base+33))-35*(a+b*base)-33*(a+b*(base+68))=0 := by grind

theorem squaredChord (x : Rat) :
  35*x^2+33*(x+68)^2-68*(x+33)^2=68*33*35 := by grind

theorem productQuadratic (D E t : Rat) :
  opening D t*opening E t=(25/48:Rat)^2*(D^2*E^2-(D^2+E^2)*t+t^2) := by
  unfold opening; grind

theorem survivalQuadratic (D E t : Rat) :
  -((opening D t)^2+(opening E t)^2)/2 =
  -(25/48:Rat)^2*((D^4+E^4)/2-(D^2+E^2)*t+t^2) := by
  unfold opening; grind

end LQG.Continuum.EPRLReggeCurvatureSignal
