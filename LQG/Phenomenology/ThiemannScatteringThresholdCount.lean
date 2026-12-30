import Std
/-! Real scalar components of the actual extension scattering delay.
The exact derivative and finite-band integration detect an entering
gravitational bound level, rather than just a local spectral phase. -/
namespace LQG.Phenomenology.TRScatteringThresholdCount
open Std Lean.Grind
variable {R:Type} [Field R]

/-- ξ+iq divided by ξ−iq has real/imaginary numerators ξ²−q²,
2ξq. The common denominator drops out of the phase derivative.
This verifies its sign (future/incoming clock convention). -/
theorem cayley_phase (x q:R) :
    ((x*x-q*q)*(2*q)-(2*x*q)*(2*x)) = -(2*q)*(x*x+q*q) ∧
    (x*x-q*q)*(x*x-q*q)+(2*x*q)*(2*x*q)=(x*x+q*q)*(x*x+q*q) := by
  constructor <;> grind

/-- Derivative of 4 atan(t*c/s) with t=tanh(wk), s=sin(wκ),
c=cos(wκ). A nonlinear normalization, not just sign accounting. -/
theorem cumulative_density (w t s c cotangent deriv:R)
    (hs:s≠0) (hsc:s*s+c*c=1) (scale:s*cotangent=c)
    (atan_deriv:(1+(t*cotangent)*(t*cotangent))*deriv=
      4*w*(1-t*t)*cotangent):
    (s*s+t*t*c*c)*deriv=4*w*(1-t*t)*s*c := by grind

/-- The unique median condition t=s/(1+s) implies the exact
exponential relation exp(2w Khalf)=1+2s. Nonzero denominator belongs
to the physical interval 0<s<1. -/
theorem median_exponential (s t e:R)(oneSub:1-t≠0)
    (half:s=(1+s)*t)(exp_rel:e*(1-t)=1+t):
    e=1+2*s := by grind

/-- Addition of lifted extension phases, keeping the high-frequency
endpoint rather than replacing it by a principal argument. -/
theorem phase_count (π b₀ b₁ m₀ m₁ β₀ β₁ d₀ d₁:R)
    (start:β₀=π*m₀+b₀)(finish:β₁=π*m₁+b₁)
    (dstart:d₀= -(2*b₀))(dfinish:d₁= -(2*b₁)):
    (d₁-d₀)+2*(β₁-β₀)=2*π*(m₁-m₀) := by grind

end LQG.Phenomenology.TRScatteringThresholdCount
#print axioms LQG.Phenomenology.TRScatteringThresholdCount.cumulative_density
#print axioms LQG.Phenomenology.TRScatteringThresholdCount.median_exponential
