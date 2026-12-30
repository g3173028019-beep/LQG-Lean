import Std

/-! Small-offset bifurcation of a physical scalar-clock mode on the original
parity-even five-diagonal mLQC-I tape. Exact algebra behind the derivative
of the regular two-source determinant. The operator and Hilbert estimates
are in tr-small-offset-soft-clock.md; no discretized spectrum is used. -/
namespace LQG.Phenomenology.ThiemannSoftClockOnset
open Std Lean.Grind

def firstHarmonic (r : Rat) := 1 - 2*r
def secondHarmonic (r : Rat) := 1 - 4*r + 4*r^3

/-- If r=1/√(1+g), the normalized cap means of cos θ and cos 2θ
give this cancellation in the source determinant. -/
theorem cap_moment_source (g r : Rat) (hr : (1+g)*r*r=1) :
    (1+g)*secondHarmonic r/2-g*firstHarmonic r=(1-g)/2 := by
  have h := congrArg (fun z : Rat => 2*r*z) hr
  unfold secondHarmonic firstHarmonic
  grind

/-- Endpoint source rows: j = −2,−1 pick signed harmonic 1/j,
not 1/|j|. -/
theorem first_row_slope (g h₁ h₂ : Rat) :
    -((1+g)*(-h₂/2)+(-g)*(-h₁))=(1+g)*h₂/2-g*h₁ := by grind

theorem cap_second_harmonic (g r : Rat) (hr : (1+g)*r*r=1) :
    1-8*r+4*(2+g)*r^3=secondHarmonic r := by
  have h := congrArg (fun z : Rat => 4*r*z) hr
  unfold secondHarmonic
  grind

/-- At the endpoint the regular reduced determinant is q even if the
upper right entry is nonzero. This is not a statement about a zero clock
state in the actual integer-volume parity sector. -/
theorem limit_determinant (q upper : Rat) : q*1-upper*0=q := by grind

/-- Differentiating at the simple zero: B21'=0 and B22(0)=1. -/
theorem tilted_simple_root (g qa p u : Rat) (hq : p=(1-g)/2)
    (ht : qa*1 + p*1 + 0*0 - u*0=0) : qa=(g-1)/2 := by grind

theorem upper_lower (g : Rat) :
    (1<g → 0<(g-1)/2) ∧ (g<1 → (g-1)/2<0) := by
  constructor <;> intro h <;> grind

end LQG.Phenomenology.ThiemannSoftClockOnset
#print axioms LQG.Phenomenology.ThiemannSoftClockOnset.cap_moment_source
