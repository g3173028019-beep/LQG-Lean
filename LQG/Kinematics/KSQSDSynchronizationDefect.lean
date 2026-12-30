import LQG.Kinematics.KSQSDRawLocalGuardDynamics
import LQG.Kinematics.KSQSDGeneralizedRiggingClock

/-! The common homogeneous scalar and independent chosen
local scalar branches have a genuine synchronization
defect. Keep the local negative spectra and both
noncommuting volume wings. -/
namespace LQG.Kinematics.KS.QSDSynchronizationDefect
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- On the true nonzero local volume domain the synchronized
ordered amplitude differs from the sum of local positive
roots by the genuine volume-fraction commutator. -/
theorem order_difference (a k b w : R) (h:a*b*w=1) :
    a*k*b*w-k=(a*k-k*a)*b*w := by
  calc
    _=a*k*b*w-k*(a*b*w) := by rw [h]; grind
    _=_ := by grind

/-- Both positive and negative roots of the local raw
density are retained in the actual quadratic identity. -/
theorem signed_local_density (v mi hp hm h : R)
    (hv:mi*v=1) (vh:v*mi=1)
    (hs:hp-hm= -(v*h*v+v*h*v)) :
    mi*hp*mi-mi*hm*mi= -(h+h) := by
  calc
    _=mi*(hp-hm)*mi := by grind
    _= -((mi*v)*h*(v*mi)+(mi*v)*h*(v*mi)) := by rw [hs]; grind
    _=_ := by rw [hv,vh]; grind

/-- For two commuting volume fraction amplitudes the
orthogonal complement of common synchronization is the
actual pairwise difference, not a mean-field replacement. -/
theorem two_site_gram (a b x y : R)
    (hab:a*b=b*a) :
    x*(a*a+b*b)*x+y*(a*a+b*b)*y
       -(x*a+y*b)*(a*x+b*y)
     =(x*b-y*a)*(b*x-a*y) := by
  calc
    _=x*b*b*x+y*a*a*y-x*a*b*y-y*b*a*x := by grind
    _=x*b*b*x+y*a*a*y-x*(a*b)*y-y*(b*a)*x := by grind
    _=x*b*b*x+y*a*a*y-x*(b*a)*y-y*(a*b)*x := by rw [hab]
    _=_ := by grind
end

section
variable {F : Type} [CommRing F]
/-- Classical two-cell scalar momentum defect in denominator-free
form. It vanishes exactly for equal local scalar velocity. -/
theorem classical_two_cell_defect (v w p q : F) :
    w*w*p*p+v*v*q*q-2*v*w*p*q=(w*p-v*q)^2 := by grind
end
end LQG.Kinematics.KS.QSDSynchronizationDefect

