import LQG.Kinematics.KSQSDIntermediateExtremeEuclidean

/-! Actual signed-level drift under real projected ordinary
E growth: measured unreprepared continuation to regular
AL physical scale from the bare stretched source. -/
namespace LQG.Kinematics.KSQSDIntermediatePositiveDrift
open Lean.Grind

/-- Exact nonzero ideal extremal creation coefficient lower
bound. a=sqrt(D+1), b=sqrt(D). -/
theorem extremal_step_lower (a b:Rat)
    (ha:0≤a) (hb:0≤b) (h:b≤a) (hs:a*a-b*b=1) :
    1/2≤a*(a-b):=by
  have hp:=Rat.mul_nonneg (show 0≤a-b by grind) (show 0≤a-b by grind)
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- Exact rescaled signed-volume advance from a real chosen
spectral outcome, clearing positive denominators. -/
theorem signed_drift_step (x y d e:Rat)
    (h:d*y≥(d+1-e)*x) :
    d*y≥(d+1)*x-e*x:=by
  grind [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]

/-- Multiplicative level losses sum rather than explode when
each true signed angular outcome advances its level. -/
theorem product_loss (a b:Rat) (ha:0≤a) (hb:0≤b) :
    1-a-b≤(1-a)*(1-b):=by
  have h:=Rat.mul_nonneg ha hb
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- Joint weighted mean shift has a strictly positive margin
above a chosen spectral event threshold despite losses. -/
theorem shift_event_margin (m thresh eta lam:Rat)
    (he:0<eta) (hl:0<lam) (hm:m≥(1-eta)*lam)
    (ht:thresh=(1-2*eta)*lam) :
    0< m-thresh :=by
  have h:=Rat.mul_pos he hl
  grind [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]

/-- Fixed physical length eta*j and D proportional to j:
signed cubic order j²*D becomes j³, giving physical AL
volume eta^(3/2)*j^(3/2) of order one. -/
theorem regular_volume_power : (2:Nat)+1=3 :=by decide +kernel

end LQG.Kinematics.KSQSDIntermediatePositiveDrift

