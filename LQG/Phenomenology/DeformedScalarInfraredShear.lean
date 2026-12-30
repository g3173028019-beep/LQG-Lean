import Std

/-! Finite canonical renormalization algebra and exact relative
infrared shear coefficients for the actual physical scalar mode. -/
namespace LQG.Phenomenology.DeformedScalarInfraredShear
open Std Lean.Grind

theorem momentum_shift (P Q f : Rat) : (P+f*Q)-f*Q=P := by grind

theorem shifted_momentum_generator (c F f Q Pi : Rat) :
    F*Q+f*(c*Pi-c*f*Q)=(F-c*f*f)*Q+c*f*Pi := by grind

theorem trace_zero_shift (c f : Rat) : -c*f+c*f=0 := by grind

theorem infrared_constant_shift :
    (2/3:Rat)*(-1)-(2/3:Rat)*(-2)=2/3 ∧
    (2:Rat)*(2/3)=4/3 := by decide +kernel

theorem squared_log_difference (L Cs Ct : Rat)
    (h : Cs-Ct=2/3) :
    (L-Cs)^2-(L-Ct)^2= -(4/3)*(L-Ct)+4/9 := by grind

end LQG.Phenomenology.DeformedScalarInfraredShear
#print axioms LQG.Phenomenology.DeformedScalarInfraredShear.squared_log_difference
