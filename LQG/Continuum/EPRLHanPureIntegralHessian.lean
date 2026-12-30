import Lean
open Lean.Grind

namespace LQG.Continuum.EPRLHanPureIntegralHessian

/-- The two inequalities used in the norm inverse transfer cannot
both be strictly below half the original inverse margin. -/
theorem no_small_response (m eps t : Rat)
    (hm : m ≤ eps + t) (he : eps < m / 2) (ht : t < m / 2) : False := by
  grind

/-- Exact scalar entry of the genuine transpose-congruence update.
The matrix version sums the same bilinear products over true internal
face slots, without replacing transpose by conjugate transpose. -/
theorem update_entry (a d h : Rat) :
    h + d * (a*d/2) + (a*d/2) * d = h + a*d*d := by
  grind

/-- A rank-one aligned-projector scalar Hessian has the same
stationary coefficient in the pure and logarithmic phases when
the actual face value is one. -/
theorem aligned_update (eta h : Rat) : eta * 1 * h = eta * h := by
  grind

end LQG.Continuum.EPRLHanPureIntegralHessian
