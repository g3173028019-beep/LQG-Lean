import Std
namespace LQG.Phenomenology.ThiemannDoubleCorner
open Std Lean.Grind
def L (h:Rat) := h*(h+2)
def Den (h u:Rat) := (h^2-2)*u^2+4*u+h^2-2
theorem susceptibility (h u : Rat) :
    (1+h)*Den h u=(1+h)*L h*(u^2-1)+2*h*L h-2*((u-1)*(1+h)+h)^2 := by
  unfold Den L;grind
theorem plus_resistance (h u : Rat) :
    Den h u*(16*(h+1)-8*L h)+8*(L h+2*(u-1-h))^2=
    8*h*(2-h)*u^2*L h := by unfold Den L;grind
theorem branch_difference_num (h u : Rat) :
    8*h*(2-h)*u^2-8*h*(h+2)=8*h*((2-h)*u^2-(h+2)) := by grind
theorem elliptic_slope (k r : Rat) : r^2-2*k*r+k=(r-k)^2+k*(1-k) := by grind
theorem vertical_layer_sign (c e : Rat) : 4*c-1+2*c*(e-1)=2*c*(1+e)-1 := by grind
theorem soft_jost_cancellation (u : Rat) :
    u-(-1)*(-u)=0 ∧ (-u)*u+(-1)=-(1+u^2) := by grind
end LQG.Phenomenology.ThiemannDoubleCorner
#print axioms LQG.Phenomenology.ThiemannDoubleCorner.plus_resistance
