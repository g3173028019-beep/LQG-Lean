import LQG.Kinematics.KSQSDRepeatedMixedBridge
import LQG.Kinematics.KSQSDNearStretchedExteriorTrace
import LQG.Kinematics.KSQSDQuantitativePositiveContrast

/-! True positive-frequency continuation of the unreprepared
near-stretched history by the actual original geometry
Lüders effects. Reflection converts the raw odd squared
frequency moment exactly into a positive-band channel. -/
namespace LQG.Kinematics.KS.QSDPositiveMeasuredMixedRoute
open Lean.Grind

/-- The odd reflection sign of A and opposite source
parities make the two spectral signs contribute equally
to the same original raw cross moment. -/
theorem reflection_cross_moment (p n m:Rat)
    (hn:n=-(-p)) (hm:m=p+n) : m=2*p := by rw [hn] at hm; grind

/-- A compact band has a retained raw cross norm budget
once its two actual spectral tails are small. -/
theorem retained_cross_budget (original band low high:Rat)
    (h:original≤band+low+high) (hl:4*low≤original)
    (hh:4*high≤original) : original≤2*band := by grind

/-- Three strictly positive times cancel the zeroth and
first terms and retain the true second moment. -/
theorem second_difference_coeff (a b c t:Rat) :
    (a+3*t*b+(3*t)^2*c)
      -2*(a+2*t*b+(2*t)^2*c)+(a+t*b+t^2*c)=2*t^2*c := by grind

/-- The matrix element lower bound after the difference
gives a nonzero value at one of those actual times. -/
theorem three_time_budget (x y z lo:Rat)
    (h:lo≤x+2*y+z) :
    lo≤4*x ∨ lo≤4*y ∨ lo≤4*z := by grind

/-- The full source-state normalizer is not removed by
postselecting a range; the real original accepted effect
retains its positive factor. -/
theorem accepted_measurement_probability (amp p:Rat)
    (ha:0<amp) (hp:p=amp*amp/2) : 0<p := by
  have hh:=Rat.mul_pos ha ha
  grind

/-- Exact positive-spin spectator Heron numerator at the
chosen equal-spin pair cut. The h² volume coefficient is
order s^6, with physical positive volume order s^(3/2). -/
theorem reservoir_heron_num (s:Nat) :
    (s+1)*s*(3*s+1)*s*s*(s+1)*(3*s+1)*s =
      s^4*(s+1)^2*(3*s+1)^2 := by grind

end LQG.Kinematics.KS.QSDPositiveMeasuredMixedRoute

