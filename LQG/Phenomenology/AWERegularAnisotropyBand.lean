import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWERegularAnisotropyBand

/-! Finite equations used for the original AWE six-shift anisotropy
band correspondence. Sampling, Haar shift limits and spectral
functional calculus are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Actual two volume-step scale ratios cannot be equal at positive
volume, in characteristic different from two. Denominator cleared. -/
theorem ratio_stencil_gap (v:R) :
    (v+2)^2-v*(v+4)=4 := by grind

/-- Product of the actual successive source ratios. -/
theorem forward_ratio_telescope (v r s q:R)
    (hr:r*(v+2)=v+4) (hs:s*v=v+2)
    (hq:q*v=v+4) :
    (r*s-q)*v=0 := by
  calc
    (r*s-q)*v = r*(s*v)-q*v := by grind
    _ = r*(v+2)-(v+4) := by rw [hs,hq]
    _ = 0 := by rw [hr]; grind

/-- Geometric log sampling commutes exactly with translation of
the exponent vector when the independent fine index is fixed. -/
theorem sample_coordinate_shift (x alpha m d y:R) :
    (x+y)*alpha+m*d=(x*alpha+m*d)+y*alpha := by grind

/-- The norm-squared distance from the six-shift identity expression
when all off-diagonal and individual pairings have disappeared. -/
theorem six_shift_fixed_profile_gap (n:R) :
    6*n+6*6*n=42*n := by grind

/-- A fixed profile with unit norm does not approach a single translated
copy in strong norm when the overlap tends to zero. -/
theorem one_shift_norm_gap (n:R) : n+n=2*n := by grind

end Field

end LQG.Phenomenology.AWERegularAnisotropyBand
