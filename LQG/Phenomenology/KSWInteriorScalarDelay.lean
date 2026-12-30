import Std

/-! Exact finite algebra for actual KSW trapped-region radial scalar
wave transmission and surface gravity comparison. The Dirac Volterra
measure construction and Sobolev horizon estimates remain analytical. -/
namespace LQG.Phenomenology.KSWInteriorScalarDelay
open Std Lean.Grind

theorem horizon_ratio_numerator (q H h α : Rat)
    (hh : h=q*H) (hα : α=h^3*(2-h)) (hα' : α=H^3*(2-H)) :
    H^3*((1-q^4)*H-2*(1-q^3))=0 := by grind

theorem gravity_difference_factor (q : Rat) :
    (q^2+2*q+3)-q^2*(3*q^2+2*q+1) =
    (1-q)*(1+q)*(3*q^2+2*q+3) := by grind

theorem gravity_double_factor (q : Rat) :
    q^2+2*q+3-2*q^2*(3*q^2+2*q+1) =
    3+2*q-q^2-4*q^3-6*q^4 := by grind

theorem gravity_ratio_example :
    ((1/2 : Rat)^2+2*(1/2)+3) = 17/4 ∧
    2*(1/2 : Rat)^2*(3*(1/2)^2+2*(1/2)+1)=11/8 ∧
    (17/4 : Rat)>11/8 := by decide +kernel

theorem zero_frequency_wronskian (a b : Rat) (h : a*a-b*b=1) :
    (a+b)*(a-b)=1 := by grind

theorem dirac_change_algebra (u c h w : Rat) :
    ((h*u-w*c)+(-w*u-h*c))/2 =
      -w*((u+c)/2)+h*((u-c)/2) ∧
    ((h*u-w*c)-(-w*u-h*c))/2 =
      w*((u-c)/2)+h*((u+c)/2) := by grind

end LQG.Phenomenology.KSWInteriorScalarDelay
#print axioms LQG.Phenomenology.KSWInteriorScalarDelay.gravity_difference_factor
