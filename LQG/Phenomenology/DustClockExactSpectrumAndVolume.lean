import Std
/-! Exact finite algebra behind the distinguished original dust-clock
LQC full spectral classification and basis-state volume law.
Infinite unitary spectral representation is analytical. -/
namespace LQG.Phenomenology.DustClockExactSpectrumAndVolume
open Std Lean.Grind
variable {R : Type} [Field R]

theorem laguerre_generating_denominator (z w : R) :
    (1-z)*(1-w)+z*(1-w)+w*(1-z)=1-z*w := by grind

theorem matrix_generator_diagonal (a i : R) (hi:i*i= -1) :
    (-i*a/2)*(-i*a/2)+(-i)*i=1-a*a/4 := by
  have hs : (-i*a/2)*(-i*a/2)+(-i)*i=(i*i)*(a*a/4-1) := by grind
  rw [hs,hi]
  grind

theorem volume_mean_factor (b : R) : 2*(1+2*b)=2+4*b := by grind
theorem volume_variance_factor (b : R) : 2*b*(1+b)=2*b+2*b*b := by grind

end LQG.Phenomenology.DustClockExactSpectrumAndVolume
#print axioms LQG.Phenomenology.DustClockExactSpectrumAndVolume.laguerre_generating_denominator
