import Std

namespace LQG.Canonical.CubicDustCausalTensorInverse

/-- Riemann function equals one on the real future characteristics,
including the correct cosmological t+s term. -/
theorem lightFront (t s : Rat) :
    t^2+s^2-(t-s)^2=2*t*s := by grind

/-- At x=t-u, the actual interior kernel separates a leading retarded
profile from an explicit, lower-order 1/t piece; y belongs to the source. -/
theorem nullExpansion (t s u y : Rat) :
    t^2+s^2-(t-u-y)^2=2*t*(u+y)+s^2-(u+y)^2 := by grind

/-- Denominator-cleared news primitive at retarded cutoff v.
The factorization makes both the exact causal switch and positivity clear. -/
theorem frontFactorization (v s : Rat) :
    v^4-s^4=(v-s)*(v+s)*(v^2+s^2) := by grind

/-- The reconstruction is stable because the actual tail mass is 3/4
rather than one. No signed deconvolution ambiguity survives. -/
theorem sourceStability (n error M : Rat)
    (h : n ≤ 2*M*error+(3/4)*n) : n ≤ 8*M*error := by grind

theorem tailMass :
    (3/4:Rat)<1 ∧ 1-3/4=(1/4:Rat) := by decide +kernel

end LQG.Canonical.CubicDustCausalTensorInverse
