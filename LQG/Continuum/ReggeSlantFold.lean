import Init.Grind
/-! Local ordinary fold of the one genuinely free squared edge in the
non-cospherical diamond slab. This file validates the symbolic reduction
and the representative coefficients, not the analytical Airy theorem. -/
namespace LQG.Continuum.ReggeSlantFold
def cubNum (r s q : Rat) := -r^2+6*r*s+4*q*(r+s)-s^2
theorem balanced_true_cubic_num (r s q : Rat) (h : 2*q=r+s) :
  cubNum r s q=(r-s)^2+12*r*s := by unfold cubNum; grind
def trueC : Rat := -(1^4+10*1^2*7^2+7^4)/(16*1^3*7^3*5*(1/5))
def trueH : Rat := (25-49)/(8*1*7*5*(1/5))
theorem true_original_slab_values :
    trueC= -723/1372 ∧ trueH= -3/7 ∧ -trueC/(2*trueH)= -241/392 := by
  decide +kernel
theorem one_edge_taub (v : Rat) (h : (-723:Rat)*v^2=0) : v=0 := by grind
theorem saddle_separation (c h w x : Rat) (eq : 2*h*w= -c*x^2) :
    (h*w*x+c*x^3/6)-(h*w*(-x)+c*(-x)^3/6)= -2*c*x^3/3 := by grind
theorem true_shape_branch_tangent :
    -(2:Rat)*(-5/7)/trueC= -1960/723 := by decide +kernel
#print axioms balanced_true_cubic_num
#print axioms true_original_slab_values
end LQG.Continuum.ReggeSlantFold
