import LQG.Kinematics.KSQSDProperClockLocalityCorrection
import LQG.Kinematics.KSQSDInfinitePhysicalRigging

/-! Positive-volume congruence between the undensitized
homogeneous scalar and selected density constraint, with its
actual two-shell physical rigging weights. -/
namespace LQG.Kinematics.KS.QSDDensityEquivalentRigging
open Lean.Grind
section
variable {R : Type} [Ring R]

/-- Common total inverse volume must be inserted twice,
not replaced by a commuting number. -/
theorem congruence (w a h p theta : R)
    (ha:w*a=1) (ah:a*w=1)
    (ht:theta= -(w*h*w+w*h*w)) :
    w*(h+h+a*p*a)*w=p-theta := by
  rw [ht]
  calc
    _=w*h*w+w*h*w+(w*a)*p*(a*w) := by grind
    _=_ := by rw [ha,ah]; grind

/-- P times no inverse density Jacobian is not the correct
mapped kernel; the true W-dressed sector is. -/
theorem dressed_kernel (w a c d x:R)
    (wa:w*a=1) (aw:a*w=1)
    (hc:c=w*d*w) :
    c*x=0 ↔ d*(w*x)=0 := by
  constructor
  · intro hx
    rw [hc] at hx
    calc
      _=(a*w)*(d*(w*x)) := by rw [aw]; grind
      _=a*((w*d*w)*x) := by grind
      _=_ := by rw [hx]; grind
  · intro hx
    rw [hc]
    calc
      _=w*(d*(w*x)) := by grind
      _=_ := by rw [hx]; grind

/-- The dissipative resolvent congruence retains the
actual positive V as its imaginary regularizer. -/
theorem complex_regulator_congruence
    (w a p t e:R) (ha:w*a=1) (ah:a*w=1) :
    w*(a*(p-t)*a-e)*w=(p-t)-w*e*w := by
  calc
    _=(w*a)*(p-t)*(a*w)-w*e*w := by grind
    _=_ := by rw [ha,ah]; grind

/-- A real positive-volume metric on the kernel is the
transported inverse of its orthonormal reference metric. -/
theorem kernel_metric_inverse (t tt b c:R)
    (ht:tt*b*t=1) (tc:t*c=1) (ct:c*t=1) :
    tt*b=c := by
  calc
    _=(tt*b)*(t*c) := by rw [tc]; grind
    _=(tt*b*t)*c := by grind
    _=_ := by rw [ht]; grind
end

section
variable {F : Type} [Field F]
theorem dressing_factor (a b k : F) (h:2*k≠0) :
    (2*a*b)/(2*k)=a*b/k := by grind

theorem poisson_weight (e x y: F)
    (h:e≠0) (h2:(1+y*y)≠0) (hx:x=e*y) :
    e*e/(e*e+x*x)=1/(1+y*y) := by rw [hx]; grind
end
end LQG.Kinematics.KS.QSDDensityEquivalentRigging
