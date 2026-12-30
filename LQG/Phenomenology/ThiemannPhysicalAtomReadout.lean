import Std
/-! Actual inverse-volume bond and normalization margins for the certified
positive-frequency embedded mode on v=1+4Z, gamma=2. The infinite norm tail
is controlled by a periodic Sobolev estimate, not a box postselection. -/
namespace LQG.Phenomenology.ThiemannPhysicalAtomReadout
open Std Lean.Grind

theorem near_two_margin (x : Rat) :
    9*x*(x+4)-4*(x+2)^2 = 5*(x-1)*(x+5)+9 := by grind
theorem far_two_margin (x : Rat) :
    25*x*(x+8)-9*(x+4)^2=16*(x-1)*(x+9) := by grind
/-- The only actual quarter-lattice sign-crossing bonds: v=−3 for d=1
and v=−3,−7 for d=2. The norm denominator uses both absolute endpoints. -/
theorem quarter_cross : (4:Rat)*(-3+2)^2≤9*3*1 ∧
    (9:Rat)*(-3+4)^2≤25*3*5 ∧ (9:Rat)*(-7+4)^2≤25*7*1 := by grind
theorem original_density_bound :
    (11/2:Rat)+2*4*(3/2)+2*(5/4)*(5/3)=65/3 := by grind
theorem high_fold (j : Rat) (h : 9 ≤ j) :
    j+1/4 ≤ (37/36)*j := by grind

theorem raw_site_weight (site norm : Rat)
    (hs : 41531/100000≤site) (hn : norm≤77035/100000) :
    (539/1000)*norm < site := by grind
theorem normalized_negative (num norm : Rat)
    (h : num < -(7224/10000)) (hn : norm≤77035/100000) :
    num < -(234/1000)*4*norm := by grind
theorem negative_probability (mean mass : Rat)
    (h : mean < -(234/1000)) (bound : -(65/12)*mass≤mean) :
    43/1000 < mass := by grind
theorem square_weight (x : Rat) (hx : 539/1000 < x) :
    29/100 < x*x := by
  have a:=Rat.mul_lt_mul_of_pos_left hx (show 0<x by grind)
  have b:=Rat.mul_lt_mul_of_pos_right hx (show (0:Rat)<539/1000 by grind)
  grind
end LQG.Phenomenology.ThiemannPhysicalAtomReadout
#print axioms LQG.Phenomenology.ThiemannPhysicalAtomReadout.original_density_bound
#print axioms LQG.Phenomenology.ThiemannPhysicalAtomReadout.raw_site_weight
