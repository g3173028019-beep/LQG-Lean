import Init.Grind
/-! Physical winding Gram and two independent zero-mode Kasner shears. -/
namespace LQG.Continuum.ReggeKasnerMarkedCross
theorem upper_shear_preserves_area (x y a : Rat) :
 x^2*(y^2+a^2*x^2)-(a*x^2)^2=(x*y)^2 := by grind
theorem lower_shear_preserves_area (x y a : Rat) :
 (x^2+a^2*y^2)*y^2-(a*y^2)^2=(x*y)^2 := by grind

/-- Recover squared loop cross term without a coordinate-angle reading. -/
theorem winding_diff (a x y : Rat) :
 ((1+a)*x)^2+y^2-(((1-a)*x)^2+y^2)=4*a*x^2 := by grind
theorem frame_transport (A B r s a z v : Rat)  :
 let q:=A*a+B*z
 let p:=v*(A*a-B*z)
 (2*v*(A*r*a+B*s*z)=v*(r+s)*q+(r-s)*p) ∧
 (2*v*(A*r*a-B*s*z)=v*(r-s)*q+(r+s)*p) := by grind
/-- In areal time the canonical Q (not q) momentum is e^P(p-vq). -/
theorem conserved_Q_charge (r s a b v : Rat) (h : r*s=1) :
 r*(v*(a*r-b*s)-v*(a*r+b*s))= -2*v*b := by grind

theorem specific_transfer_det : (65:Rat)*65-21*189=16^2 := by grind
#print axioms frame_transport
end LQG.Continuum.ReggeKasnerMarkedCross
