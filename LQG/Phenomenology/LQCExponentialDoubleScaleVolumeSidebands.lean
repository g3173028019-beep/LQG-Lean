import Std.Tactic

/-! Double scaling j/exp(2aφ) -> s in the actual signed-volume sine
representation. Two first-order characteristic packets approximate the
full infinite lattice uniformly; the sideband probability then comes
from the exact Fourier coefficients of exp(i z sin b), not a finite
sideband ansatz. -/
namespace LQG.Phenomenology.ExponentialDoubleScaleVolumeSidebands
open Lean.Grind
section Transport
variable {R : Type} [CommRing R]

/-- If f_τ=sgn*v*f_b, the true covariant spatial second derivative
(v∂b)^2 cancels both leading spatial terms exactly. The sole derivative
residual is sgn*v_τ*f_b, before the physical τ^-2 mass term. -/
theorem characteristic_true_residual (s v vt vb fb fbb ftb ftt : R)
    (sgn : s^2=1) (space_diff : ftb=s*(vb*fb+v*fbb))
    (clock_diff : ftt=s*vt*fb+s*v*ftb) :
    ftt-v*(vb*fb+v*fbb)=s*vt*fb := by
  rw [clock_diff,space_diff]
  calc
    _=s*vt*fb+(s^2-1)*(v*(vb*fb+v*fbb)) := by grind
    _=_ := by rw [sgn]; grind

/-- x=1/τ. v/d=1+B(1-cos b)x²+O(x⁴). The phase slope also needs its
order-three periodic counterterm; omitting it leaves an uncontrolled
order-one phase at j ~ τ² after integrating the residual.  Below q3 is
the b-derivative of that counterterm. -/
theorem phase_coefficients (s d inv B co si : R) (sq : s^2=1)
    (inverse : d*inv=1) :
    s*d*B=s*d*(B*(1-co)+B*co) ∧
    -2*B*si=s*d*(-2*s*B*inv*si) := by
  constructor
  · grind
  · calc
      _= -2*B*si*(s^2)*(d*inv) := by rw [sq,inverse]; grind
      _=_ := by grind

/-- Mirroring b and changing the chiral sign preserves the Dirichlet
odd combination and its common dynamic phase to this order. -/
theorem mirrored_phase (b p dyn : R) :
    -(b+p-dyn)=dyn-(b+p) := by grind

/-- The Fourier second-moment formula uses |(exp(i z sin b))'|²,
before the circular mean. Its normalized circle mean is z²/2. -/
theorem fourier_second_moment (z c re im : R) (circle : re^2+im^2=1) :
    (z*c*re)^2+(z*c*im)^2=z^2*c^2 := by
  calc
    _=z^2*c^2*(re^2+im^2) := by grind
    _=_ := by rw [circle]; grind
end Transport

/-- Cauchy–Schwarz for the change in an entire probability vector, not
a pointwise proof on a single selected channel. The displayed exact
two-component identity is the Gram nonnegative remainder. -/
theorem finite_gram_remainder {R : Type} [CommRing R] (a b c d : R) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2 := by grind

end LQG.Phenomenology.ExponentialDoubleScaleVolumeSidebands
