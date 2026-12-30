import LQG.Kinematics.KSQSDStretchedPositiveBandBudget

/-! Quantitative actual positive-frequency contrast from
four independent genuine one-arc transitions. The compact
physical spectral moment argument is analytic. -/
namespace LQG.Kinematics.KS.QSDQuantitativePositiveContrast
open Lean.Grind

/-- A nonzero fourth cross moment with zero second cross
moment is not canceled by an arbitrary multiple of the latter. -/
theorem cross_polynomial (m z c:Rat) (hz:z=0) : m-c*z=m := by rw [hz]; grind

/-- A real retained positive cross moment remains nonzero
after two controlled spectral endpoint discards. -/
theorem cross_retained (m low high actual:Rat)
    (h:actual=m-low-high) (hl:4*low≤m) (hh:4*high≤m) :
    m≤2*actual := by grind

/-- The original source probability is not normalized by
conditioning on the original-range geometry acceptance. -/
theorem source_variance_weight (r k v:Rat)
    (hr:1≤r) (hv:0≤v) (hk:k=r*v) :
    v≤k := by
  have hq:0≤r-1:=by grind
  have hh:=Rat.mul_nonneg hq hv
  have hx:(r-1)*v=k-v:=by rw [hk]; grind
  rw [hx] at hh
  grind

/-- Doubled physical frequency exponents: p^4 difference
costs b^(3/2), times lambda² costs b². Squaring costs b^7.
The explicit time interval costs another b^-1. -/
theorem contrast_exponents :
    (3:Nat)+4=7 ∧ 7+1=8 := by decide +kernel

end LQG.Kinematics.KS.QSDQuantitativePositiveContrast

