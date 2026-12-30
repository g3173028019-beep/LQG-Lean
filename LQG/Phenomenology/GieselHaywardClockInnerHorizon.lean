import Std

/-! Finite algebra for the actual Hayward class II∩III metric,
inner-horizon threshold and physical-clock photon energy. -/
namespace LQG.Phenomenology.GieselHaywardClockInnerHorizon
open Std Lean.Grind

def hor (rs alpha r : Rat) : Rat := r*r*r-rs*r*r+alpha*alpha*rs

theorem positive_horizon_minimum (rs a : Rat) :
    hor rs a (2*rs/3)=rs*(a*a-4*rs*rs/27) := by unfold hor; grind

theorem negative_minimum_condition (rs a : Rat)
    (h : 4*rs*rs>27*a*a) (hrs : 0<rs) :
    hor rs a (2*rs/3)<0 := by
  rw [positive_horizon_minimum]
  have h1 : 0 < 4*rs*rs/27-a*a := by grind
  have h2 := OrderedRing.mul_pos hrs h1
  grind

theorem outgoing_killing_energy (v tdot : Rat) :
    (1-v*v)*tdot-v*(1-v)*tdot=(1-v)*tdot := by grind

theorem peg_clock_energy (v : Rat) :
    (1-v*v)-v*(1-v)=1-v := by grind

theorem horizon_norm (v : Rat) : (1-v)*(1+v)=1-v*v := by grind

end LQG.Phenomenology.GieselHaywardClockInnerHorizon
#print axioms LQG.Phenomenology.GieselHaywardClockInnerHorizon.positive_horizon_minimum
#print axioms LQG.Phenomenology.GieselHaywardClockInnerHorizon.outgoing_killing_energy
