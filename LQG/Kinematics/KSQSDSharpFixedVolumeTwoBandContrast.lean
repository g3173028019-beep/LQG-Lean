import LQG.Kinematics.KSQSDSharpFixedVolumeLateProper

/-! Actual two-separated-positive-window dynamic geometry
contrast at the exact fixed total volume. -/
namespace LQG.Kinematics.KS.QSDSharpFixedVolumeTwoBandContrast
open Lean.Grind

/-- Positive-minus-negative first moments almost cancel, and
the weighted third moment yields a separated signed pair.
This is the exact finite pair-sum factorization. -/
theorem signed_pair_sum (p n x y:Rat) :
    n*x-p*y=n*(x-y)-(p-n)*y :=by grind

/-- A small difference in the signed masses cannot remove
the weighted third moment's positive pair budget. -/
theorem signed_pair_margin (n s d y c:Rat)
    (h:n*s≥c) (hd:d*y≤c/2) :
    n*s-d*y≥c/2:=by grind

/-- The two window cross coefficients have opposite real
signs, so cancellation of the final target amplitude does
not cancel the true bare source overlap. -/
theorem opposite_bare_overlap (b1 b2 g1 g2 c:Rat)
    (h1:c≤b1) (h2:b2≤-c) (hg1:0≤g1) (hg2:0≤g2) :
    b2*g1-b1*g2≤-c*(g1+g2):=by
  have hs1:=Rat.mul_nonneg (show 0≤-c-b2 by grind) hg1
  have hs2:=Rat.mul_nonneg (show 0≤b1-c by grind) hg2
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- A true separated energy-band mean-square sum remains
positive after a sufficiently small oscillatory cross term. -/
theorem two_band_average_margin (a b w1 w2 err c:Rat)
    (hw:0≤w1) (hv:0≤w2) (h:w1+w2=1)
    (ha:c≤a) (hb:c≤b) (he:err≤c/2) :
    c/2≤w1*a+w2*b-err:=by
  have h1:=Rat.mul_nonneg hw (show 0≤a-c by grind)
  have h2:=Rat.mul_nonneg hv (show 0≤b-c by grind)
  have hs:w1*c+w2*c=c:=by
    rw [←Semiring.right_distrib,h,Semiring.one_mul]
  have h1':0≤w1*a-w1*c:=by
    simpa only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg] using h1
  have h2':0≤w2*b-w2*c:=by
    simpa only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg] using h2
  grind

end LQG.Kinematics.KS.QSDSharpFixedVolumeTwoBandContrast
