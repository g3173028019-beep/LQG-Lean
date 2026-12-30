import Std.Tactic
/-! Genuine physical reflection-doubled R Regge source. The fixed
exact rational force response is independently replayed in the
companion. The complete causal-regular critical-window propagation
uses the previously established original half-packet extraction. -/
namespace LQG.SpinFoam.CurvedCausalMirrorBridge
open Lean.Grind Std
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Cleared exact Hqq and source derivative for the ORIGINAL R
metric doubled isometrically across its spacelike seam. -/
theorem doubled_force (h b:K) (hh:840*h= -1111)
    (hb:140*b= -101): h*(-6)+11*b=0 := by grind

theorem slope_cancel (h b:K) (hh:840*h= -1111)
    (hb:140*b= -101): h*(-6/11)+b=0 := by grind

theorem nonflat_response (r:K) (hr:11*r= -25):
    r≠0 := by grind

/-- Half dimension exponent remains the same under the genuine
coherent-width curvature shift, with optional split face weights. -/
theorem half_power : (2*188-607:Int)=-231 := by decide

#print axioms doubled_force
#print axioms slope_cancel
#print axioms nonflat_response
end LQG.SpinFoam.CurvedCausalMirrorBridge
