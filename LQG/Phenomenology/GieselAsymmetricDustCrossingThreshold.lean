import Std

/-! Exact finite derivative polynomial and endpoint threshold for the
actual asymmetric class II∩III dust bounce. -/
namespace LQG.Phenomenology.GieselAsymmetricDustCrossingThreshold
open Std Lean.Grind

theorem expansion_derivative_numerator (A w : Rat) :
    (1-2*w)*(1-2*A*w)-4*A*w*(1-w)
      = 1-(2+6*A)*w+8*A*w*w := by grind

theorem endpoint_derivative_numerator (A w : Rat)
    (h : A*w=1) :
    A*(1-(2+6*A)*w+8*A*w*w)=6-5*A := by grind

theorem bounce_derivative_numerator (A w : Rat)
    (h : 2*A*w=1) :
    2*A*(1-(2+6*A)*w+8*A*w*w)=2-4*A := by grind

theorem shell_slope_reconstruction (p s h : Rat) (H : p+s*h=1) :
    s*h=1-p := by grind

theorem curvature_crossing_numerator (s h hz hzz : Rat) :
    2*s*(2*h*hz+hzz)+4*s*h*hz=2*s*(hzz+4*h*hz) := by grind

end LQG.Phenomenology.GieselAsymmetricDustCrossingThreshold
#print axioms LQG.Phenomenology.GieselAsymmetricDustCrossingThreshold.expansion_derivative_numerator
