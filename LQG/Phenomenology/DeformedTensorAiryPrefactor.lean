import Std

/-! Finite exact canonical and Wronskian algebra for the regular
Omega-LQC tensor two-turning-point transfer prefactor. -/
namespace LQG.Phenomenology.DeformedTensorAiryPrefactor
open Std Lean.Grind

theorem regular_dual_symplectic (ak b H : Rat)
    (h : ak*b=1) :
    0*(-H*b)-b*(-ak)=1 := by grind

theorem opposing_growing_wronskian (l r lambda : Rat) :
    r*(lambda*l)-(-lambda*r)*l=2*lambda*l*r := by grind

theorem normalized_growing_coefficient :
    (2:Rat)/2=1 := by decide +kernel

theorem asymptotic_trace_coefficient (s t : Rat)
    (h : s*t=1) :
    (s-t)^2=s*s+t*t-2 := by grind

end LQG.Phenomenology.DeformedTensorAiryPrefactor
#print axioms LQG.Phenomenology.DeformedTensorAiryPrefactor.regular_dual_symplectic
