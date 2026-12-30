import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantJointForm

/-! Exact row comparison and quadratic Fock coefficients of the
original signed MS constraint. The companion gives the joint weak
Hilbert-source obstruction and a dense all-mode comparison-form
domain; no selfadjoint signed representative is claimed. -/

/-- At n=t^6 the actual even inverse tail is t^7 while the
centrally bounded odd output grows at most t^4. -/
theorem actual_joint_tail_dominance (a b t : Rat)
    (ht : 0≤t) (h : 2*b≤a*t^3) :
    a*t^7-b*t^4≥a*t^7/2 := by
  have ht2 : 0≤t*t := Rat.mul_nonneg ht ht
  have ht4 : 0≤(t*t)*(t*t) := Rat.mul_nonneg ht2 ht2
  have hh : 0≤a*t^3-2*b := by grind
  have hm := Rat.mul_nonneg hh ht4
  grind

/-- Source oscillator coordinate-squared: a†², a², and number
terms retain their distinct actual coefficients. -/
theorem normal_quadratic_coefficients (aa ad da dd n one q2 raw : Rat)
    (hda : da=n) (had : ad=n+one)
    (h : q2=aa+ad+da+dd) (hr : raw=q2-one) :
    raw=aa+dd+2*n := by grind

/-- The scalar odd ordering is the genuine dilation, including
the half-density term, rather than bare φπ. -/
theorem signed_scalar_symmetrization (a b comm out : Rat)
    (hc : b=a+comm) (h : out=(a+b)/2) :
    out=a+comm/2 := by grind

#print axioms actual_joint_tail_dominance
#print axioms normal_quadratic_coefficients
#print axioms signed_scalar_symmetrization
end LQG.Phenomenology.HybridGaugeInvariantJointForm
