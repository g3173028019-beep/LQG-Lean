import Std

/-! Exact finite algebra of test incoming flux and outgoing affine
blue shift in the actual Hayward polymerized vacuum. -/
namespace LQG.Phenomenology.GieselHaywardInnerHorizonTestFlux
open Std Lean.Grind

theorem ef_velocity_numerator (e g : Rat) :
    e*(g+1)-e*(g-1)=2*e := by grind

theorem flux_denominator (g : Rat) :
    (g-1)*(g+1)=g*g-1 := by grind

theorem simple_exponential_threshold (s k : Rat) (hk : 0<k) :
    s-2*k>0 → s-k>0 := by grind

theorem weighted_power (p : Rat) :
    (p-2)+1=p-1 := by grind

end LQG.Phenomenology.GieselHaywardInnerHorizonTestFlux
#print axioms LQG.Phenomenology.GieselHaywardInnerHorizonTestFlux.ef_velocity_numerator
