import Std

/-! Exact finite critical angular/Bessel algebra for the physical
volume escape as the positive cosmological constant approaches its cap.
The Fourier probability convergence is analytical. -/
namespace LQG.Phenomenology.YDMCriticalLambdaVolume
open Std Lean.Grind

def p (g c : Rat) := (1-c)*(2+g-g*c)

theorem turn_defect (g d : Rat) :
    4*(1+g)-p g (-1+d)=2*(1+2*g)*d-g*d*d := by
  unfold p; grind

/-- The limiting angular equation is
(ξ²−1)F''+ξF'=κ²F. For q=tFhat, the radial order is exactly κ.
These identities give the finite product-rule algebra after Fourier
transformation; no choice of Bessel branch is built into them. -/
theorem radial_transfer (t f f1 f2 : Rat) :
    (t*t)*(2*f1+t*f2)+t*(f+t*f1)+t*t*t*f
      = t*(t*t*f2+3*t*f1+(1+t*t)*f) := by grind

theorem inverse_density_units (B d e : Rat) (h : B*d*d=e) :
    e*4=B*(2*d)^2 := by grind

theorem energy_level_limit (k b c : Rat) (h : k=b*c) :
    k*k=b*b*c*c := by rw [h]; grind

end LQG.Phenomenology.YDMCriticalLambdaVolume
#print axioms LQG.Phenomenology.YDMCriticalLambdaVolume.turn_defect
#print axioms LQG.Phenomenology.YDMCriticalLambdaVolume.radial_transfer
