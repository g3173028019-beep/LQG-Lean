import Init.Grind
/-! Stationary, repeated real-time Regge slab: both spatial-cap momentum
and the original temporal slant are varied, not a copied Dirichlet filling. -/
namespace LQG.Continuum.ReggeMatchedDiamond
def a : Rat := 241/54880
def mix : Rat := -723/13720
def v : Rat := -1/140
def y : Rat := 294/1109
def z : Rat := -318843/1229881
theorem exact_both_interior_rows :
    a*y^2*(y-12)+mix*z*y=0 ∧ v*z+mix*y^2/2=0 ∧ y≠0 := by decide +kernel
theorem cap_hold_is_not_a_solution :
    v*0+mix*12^2/2≠0 := by decide +kernel
theorem genuine_mixed_coefficient :
    mix= -12*a ∧ mix/v=723/98 := by decide +kernel
theorem repeated_hinge_signal :
    -(6/35:Rat)*y= -252/5545 ∧ -z/7=45549/1229881 := by decide +kernel
theorem spatial_elimination (A theta z y : Rat) (hs : 2*z= -theta*y^2) :
    A*y^2*(y-12)-12*A*z*y = A*y^2*((1+6*theta)*y-12) := by grind
#print axioms exact_both_interior_rows
#print axioms spatial_elimination
end LQG.Continuum.ReggeMatchedDiamond
