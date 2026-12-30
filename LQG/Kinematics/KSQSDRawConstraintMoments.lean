import LQG.Kinematics.KSQSDProtectedRadialTail
import LQG.Kinematics.KSQSDConeGluingAllModes

/-! A direct raw-original constraint estimate on the positive
global volume range, with an explicit missing-zero-volume
transition term and exchangeable physical source moments. -/
namespace LQG.Kinematics.KS.QSDRawConstraintMoments
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- Global zero-volume compression alone may break the exact
ordinary disjoint-star commutator. Its extra term explicitly
passes through the zero-volume space. -/
theorem compression_boundary (p q h n : R)
    (hp : p*p=p) (hq : q=1-p) (hc : h*n=n*h) :
    br (p*h*p) (p*n*p)=p*n*q*h*p-p*h*q*n*p := by
  unfold br
  rw [hq]
  have h1 : (p*h*p)*(p*n*p) = p*h*p*n*p := by
    calc
      _=p*h*(p*p)*n*p := by grind
      _=_ := by rw [hp]
  have h2 : (p*n*p)*(p*h*p) = p*n*p*h*p := by
    calc
      _=p*n*(p*p)*h*p := by grind
      _=_ := by rw [hp]
  rw [h1,h2]
  calc
    _=p*n*(1-p)*h*p-p*h*(1-p)*n*p+
       (p*h*n*p-p*n*h*p) := by grind
    _=_ := by
      have hh : p*h*n*p=p*n*h*p := by
        calc
          _=p*(h*n)*p := by grind
          _=p*(n*h)*p := by rw [hc]
          _=_ := by grind
      rw [hh]
      grind

/-- Even with a nonzero compressed commutator, its sole
extra term is [h,n] under the common volume wings. -/
theorem noncommuting_densitized (w h n : R) :
    br (w*h*w) (w*n*w) =
      w*(h*br (w*w) n-n*br (w*w) h+br h n*(w*w))*w := by
  unfold br
  grind

/-- The integrating factor eliminates feedback also in the
raw chart; the explicit compression boundary source remains. -/
theorem feedback_with_boundary (m x d f l e b : R) :
  (-m*x*m)*d+m*(x*m*(d-(f+f)*l)+e*m*l+b)
     = -(m*x*m*(f+f)*l)+m*e*m*l+m*b := by grind

theorem left_integration_boundary (m w v b : R)
    (hm : m*w*v=w) :
    m*(w*v*b*w)=w*b*w := by
  calc
    _=(m*w*v)*b*w := by grind
    _=_ := by rw [hm]
end

section
variable {F : Type} [CommRing F]
/-- Real Gram of source vectors in an invariant state,
distinct from assuming the source operators commute. -/
theorem moment_pair_bound (u v : F) :
    (u-v)^2 = u^2+v^2-2*u*v := by grind
end

theorem measured_source_scale :
    (4:Nat)-3=1 ∧ 6-3=3 ∧ 2*51>75 := by decide +kernel
end LQG.Kinematics.KS.QSDRawConstraintMoments
