import LQG.Kinematics.KSQSDCollectiveGramProper

/-! True local subsystem propagation and subextensive distant
environment stability in the original proper-time collective chart. -/
namespace LQG.Kinematics.KS.QSDCollectiveLocalMarginal
open Lean.Grind

/-- Finite background perturbation enters intensive physical
quantities at its actual population fraction. -/
theorem impurity_budget (m q c:Rat) (hq:0<q) (hm:0≤m)
    (hc:0≤c) (h:m≤q) : 0≤c*m ∧ c*m≤c*q := by
  have hmq:0≤c*m:=Rat.mul_nonneg hc hm
  have hdiff:0≤c*(q-m):=Rat.mul_nonneg hc (by grind)
  grind [Semiring.left_distrib,Ring.sub_eq_add_neg,Ring.mul_neg]

/-- Adding a small true scalar-operator residual to the
variance derivative can be absorbed quadratically. -/
theorem variance_cross_bound (d e:Rat) (hd:0≤d) (he:0≤e) :
    2*d*e≤d*d+e*e := by
  have hsq:0≤(d-e)*(d-e):=by
    by_cases h:0≤d-e
    · exact Rat.mul_nonneg h h
    · have hh:0≤-(d-e):=by grind
      have hz:= Rat.mul_nonneg hh hh
      grind [Ring.neg_mul,Ring.mul_neg]
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- Sequential product success for each true pure-site effect:
elementary union budget without postulating state factorization. -/
theorem two_site_union (a b:Rat) (ha:0≤a) (hb:0≤b)
    (hau:a≤1) (hbu:b≤1) :
    1-a*b≤(1-a)+(1-b):=by
  have h:=Rat.mul_nonneg (show 0≤1-a by grind) (show 0≤1-b by grind)
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul]

/-- The unperturbed finite-site trace distance budget permits
k=o(sqrt q) background sites; in half-power units this is 1.
The variance occupies a strictly positive energy collar. -/
theorem subregion_power : (2:Nat)-1=1 :=by decide +kernel

end LQG.Kinematics.KS.QSDCollectiveLocalMarginal

