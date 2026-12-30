import LQG.Kinematics.KSQSDProperDuration
import LQG.Kinematics.KSQSDRawConstraintMoments

/-! Linearization against independently evolving actual stars.
The common control is fixed by the conserved homogeneous shell.
The error uses second ordered moments, not a guard on the unknown
true positive-frequency trajectory. -/
namespace LQG.Kinematics.KS.QSDProductComparison
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

theorem ordered_density (w h : R) :
    -(w*h*w+w*h*w)= -(w*w*h+h*w*w)+br w (br w h) := by
  unfold br
  grind

/-- Centered volume and gravity factors retain their actual
anticommutator, without dropping the raw W-order correction. -/
theorem density_remainder (v h vc hc e : R) :
    -anti (v+vc) (h+hc)+e+anti vc hc
        +anti vc h+anti v hc
      = -anti v h+e := by
  unfold anti
  grind

theorem square_remainder (x y : R) :
    (x+x+y)*(x+x+y)
       = x*x+x*x+x*x+x*x+x*y+x*y+y*x+y*x+y*y := by grind

theorem inverse_rate_resolvent (s t a b : R)
    (as: a*s=1) (tb:t*b=1) :
    a-b=a*(t-s)*b := by
  calc
    _=a*(t*b)-(a*s)*b := by rw [tb,as]; grind
    _=_ := by grind

end

section
variable {F : Type} [CommRing F]
/-- Actual total-volume divided difference in a spectator
volume block. Both spectral values must be used. -/
theorem raw_double_commutator_entry (w wp h : F) :
    wp*wp*h-(wp*h*w+wp*h*w)+h*w*w
      = (wp-w)*(wp-w)*h := by grind

/-- Dynamic feedback follows the level set vh=constant.
The displayed derivatives are rescaled by the common 1/P. -/
theorem feedback_preserves_shell (v h current dv dh : F)
    (hv:dv= -(v*current)) (hh:dh=h*current) :
    v*dh+h*dv=0 := by rw [hv,hh]; grind

/-- The affine positive-root tangent has no arbitrary scalar
phase on the exact physical homogeneous shell. -/
theorem affine_no_constant_phase (p v h : F)
    (hs:p*p= -(v*h+v*h)) :
    p*p+v*h+h*v=0 := by rw [hs]; grind

theorem sqrt_tangent_remainder (p z : F) :
    (p+p)*(z-p)-(z*z-p*p)= -((z-p)*(z-p)) := by grind

/-- Independent centered fourth moments retain the exact factor
six; those are the terms left after all isolated factors vanish. -/
theorem centered_fourth_coefficients (x y:F) :
    (x+y)^4=x^4+4*x^3*y+6*x^2*y^2+4*x*y^3+y^4 := by grind

end
end LQG.Kinematics.KS.QSDProductComparison

