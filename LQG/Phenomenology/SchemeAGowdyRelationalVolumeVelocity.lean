import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyRelationalVolumeVelocity

/-! Exact algebra for the original Gowdy physical clock velocity,
the normalized SU(1,1) Jacobi comparison and spectral mass cancellation.
Infinite spectral asymptotics are established in the analytic companion. -/

section Field
variable {R : Type} [Field R]

/-- Differentiated positive frequency relation, cleared denominators. -/
theorem clock_derivative (w dw gamma : R)
    (h : 2*w*dw = -(2*gamma^2)) (h2:(2:R)≠0) :
    w*dw = -gamma^2 := by
  have ht := Field.mul_inv_cancel h2
  grind

theorem clock_velocity (a gamma w dw wi : R)
    (h : w*dw = -gamma^2) (hi : w*wi=1) :
    -(2*a)*dw=2*a*gamma^2*wi := by grind

/-- This is the product of the exact growing/decaying Jacobi
coefficients in the first nontrivial normalized source row. -/
theorem jacobi_square_difference (n epsilon : R) :
    (n+1)*(n+epsilon)-n*(n+epsilon-1)=2*n+epsilon := by grind

/-- Differentiation of normalized phases leads to the two opposite
stationary velocities. -/
theorem opposite_stationary_phase (x a ai dy rate : R)
    (ha:a*ai=1) (h:x = dy*ai/2-rate) (hz:x=0)
    (h2:(2:R)≠0) :
    dy=2*a*rate := by
  have hh := Field.mul_inv_cancel h2
  grind

/-- The exact spectral normalization compensates logarithmic
volume lattice spacing and the Fourier transform normalization. -/
theorem spectral_mass_cancellation (a ai pi pii p rho : R)
    (ha : a*ai=1) (hp:pi*pii=1)
    (h : p*rho=ai*pii/4) (h4:(4:R)≠0) :
    4*pi*a*p*rho=1 := by
  have hz := Field.mul_inv_cancel h4
  grind

/-- On the nonpositive physical spectral branch, the affine clock
translation derivative has denominator equal to its exact frequency. -/
theorem physical_phase_secant (a gamma l lp w wp : R)
    (h : w^2= -(2*gamma^2*l))
    (hp : wp^2= -(2*gamma^2*lp)) :
    (wp+w)*(wp-w)= -(2*gamma^2)*(lp-l) := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem derivative_positive_scale (a g wi : R)
    (ha:0≤a) (hg:0≤g) (hi:0≤wi) : 0≤(2*a*g)*wi := by
  have h1 := OrderedRing.mul_nonneg (show (0:R)≤2 by grind) ha
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 hg) hi

end Ordered

#print axioms clock_derivative
#print axioms clock_velocity
#print axioms opposite_stationary_phase
#print axioms spectral_mass_cancellation
#print axioms physical_phase_secant
end LQG.Phenomenology.SchemeAGowdyRelationalVolumeVelocity
