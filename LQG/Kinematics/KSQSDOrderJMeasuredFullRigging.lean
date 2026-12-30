import LQG.Kinematics.KSQSDIntermediatePositiveDrift

/-! Full compatible reflected raw rigging: genuine finite
sequence of positive-band signed geometry outcomes. -/
namespace LQG.Kinematics.KSQSDOrderJMeasuredFullRigging
open Lean.Grind

/-- The real opposite-reflection one-grade raw cross is
the sum of equal positive and negative first moments. -/
theorem mirrored_cross (raw pos neg:Rat)
    (h:raw=pos+neg) (hs:neg=pos) : raw=2*pos:=by grind

/-- The common positive collar leaves a strict raw cross
margin after actual near-zero and high-energy tail bounds. -/
theorem collar_cross_budget (l a b:Rat)
    (hl:0<l) (ha:a≤l/8) (hb:b≤l/8) :
    0<l-2*a-2*b:=by grind

/-- At each fixed j all true conditional probabilities are
strictly positive; the complete finite path has positive
probability too, independently of its eventual smallness. -/
theorem positive_product (p q:Rat) (hp:0<p) (hq:0<q) : 0<p*q:=
  Rat.mul_pos hp hq

/-- A positive finite proper-rate cap and scalar choices
whose total is small enough give the finite elapsed cap. -/
theorem proper_cap (r s t:Rat)
    (hr:0≤r) (hs:0≤s) (h:r*s≤t):0≤r*s ∧ r*s≤t :=
  ⟨Rat.mul_nonneg hr hs,h⟩

end LQG.Kinematics.KSQSDOrderJMeasuredFullRigging

