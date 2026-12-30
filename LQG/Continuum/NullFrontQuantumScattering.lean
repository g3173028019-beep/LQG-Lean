import Init.Grind
namespace LQG.Continuum.NullFrontQuantumScattering

/-- The exact interpolation error of one squared coordinate on one cell. -/
theorem affineSquare (a h t : Rat) :
  (1-t)*a^2+t*(a+h)^2-(a+h*t)^2=h^2*t*(1-t) := by grind

theorem lensStepDet (w d : Rat) :
  (1+w*d^2/2)^2-(d+w*d^3/4)*(w*d)=1 := by grind

theorem lensStepFree (w d x p : Rat) :
  x+d*p+(d/2)*(d*w*(x+d*p/2))=
  (1+w*d^2/2)*x+(d+w*d^3/4)*p := by grind

/-- omega(S z,E z) coefficient, in units with omega = 1. -/
theorem momentumWeylDefect (s c length : Rat) :
  s*(-length*s/24)-c*(s/8-length*c/24)=
  length*(c^2-s^2)/24-s*c/8 := by grind

theorem rankOneUpdatePreservesFlux (a q1 q2 p1 p2 : Rat) :
  q1*(p2+a*q2)-(p1+a*q1)*q2=q1*p2-p1*q2 := by grind

end LQG.Continuum.NullFrontQuantumScattering
