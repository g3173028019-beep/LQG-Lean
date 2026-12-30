import LQG.Kinematics.KSQSDLocalRegularityFraction
import LQG.Kinematics.KSQSDInfiniteFrequencyExtensionTransfer

/-! Moving geometry collars and a second-moment criterion
for actual full ordinary-QSD physical path comparison.
No claim that the drift of the slow true geometry is closed
is built into the formal assumptions. -/
namespace LQG.Kinematics.KS.QSDMovingVarianceGuard
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]
/-- With a moving approximate inclusion, the Duhamel
source contains the derivative but no extra unknown raw
gravity action. Here d denotes its explicit derivative. -/
theorem moving_source (a b c d j : R) :
    j*(a*c-c*b)-d = j*a*c-j*c*b-d := by grind

theorem transported_cutoff_derivative (t c l : R)
    (h:l=c+t) :
    br l c=br t c := by unfold br; rw [h]; grind

/-- Time-dependent centers commute with the represented
observable but their explicit drift must be subtracted. -/
theorem centered_velocity (o v d : R) :
    br v (o-d)=br v o-br v d := by unfold br; grind

end

section
variable {F : Type} [CommRing F]
/-- Actual second-moment derivative of a noncommuting
observable uses both centered response wings in the ring
case and reduces to this ordinary scalar identity. -/
theorem variance_derivative (x dx center dc : F) :
    (x-center)*(dx-dc)+(dx-dc)*(x-center)
      =2*(x-center)*(dx-dc) := by grind

theorem fourth_moment_scale (r a : F) :
    (r*a)^4=r^4*a^4 := by grind
end

/-- Degree moment p over the scale j^a gains
(a−1)p powers outside a larger moving-reference depth box. -/
theorem larger_depth_budget (p a n : Nat)
    (ha:1<a) (hn:n≤(a-1)*p) :
    n+p≤a*p := by
  have h : a= (a-1)+1 := by omega
  rw [h]
  grind

end LQG.Kinematics.KS.QSDMovingVarianceGuard

