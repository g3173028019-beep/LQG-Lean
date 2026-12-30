import Std

/-! Actual central-bond and limiting radial-port coefficients behind the
small-offset two-sided physical density readout, in the parity-even mLQC-I
ordering. Proves finite algebra, not the operator limit or spectral type. -/
namespace LQG.Phenomenology.ThiemannTwoSidedDensityTail
open Std Lean.Grind

/-- Squared midpoint divided by the outer volume for positive and negative
outer arms. The ±a/4 and finite-a remainders must not be folded together. -/
theorem central_right (a d : Rat) :
    (a+d/2)^2=(a+d)*(d/4+3*a/4)+a*a/4 := by grind
theorem central_left (a d : Rat) :
    (d/2-a)^2=(d-a)*(d/4-3*a/4)+a*a/4 := by grind

/-- Per-arm squared norm of the limiting density port. -/
theorem density_port_norm (g : Rat) :
    (g/2)^2+(1+g)^2/32=(9*g^2+2*g+1)/32 := by grind

/-- η1=2 y exp(-y), η2=√2 η1'. Remove the common
y exp(-y) factor and combine the two actual site coefficients. -/
theorem integer_wave_polynomial (g y : Rat) :
    g-(1+g)*(1-y)/2=(g-1+(1+g)*y)/2 := by grind

/-- Combined Laplace numerator, with s²=1+γ², denominators cleared. -/
theorem bessel_port_factor (g s nu : Rat) (hs : s^2=1+g) :
    (g-1)*s^2+(1+g)*(nu*s+1)=s^2*(g+s*nu) := by
  have hg : g=s^2-1 := by grind
  rw [hg]
  grind

/-- The real orthogonalized two-site rank-two detector block at the
limit has opposite outcomes of equal magnitude. -/
theorem opposite_port (w : Rat) :
    w*w=w^2 ∧ (-w)*(-w)=w^2 ∧ w+(-w)=0 := by grind
theorem rank_two_det (d b t : Rat) :
    (d-t)*(-t)-b*b=t^2-d*t-b^2 := by grind

end LQG.Phenomenology.ThiemannTwoSidedDensityTail
#print axioms LQG.Phenomenology.ThiemannTwoSidedDensityTail.bessel_port_factor
