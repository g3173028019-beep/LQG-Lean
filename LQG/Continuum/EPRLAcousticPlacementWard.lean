import Lean
import Std

/-! Exact finite algebra of the placement Ward condition and its
uniform scale bookkeeping; the analytic diffeomorphism family
and local complex phase comparison are in the note. -/
namespace LQG.Continuum.EPRLAcousticPlacementWard
open Lean.Grind

theorem imaginaryRemainderScale (h : Rat) (hh : h≠0) :
    h^2 / h = h := by
  have h1 : h*h/h=h := Rat.mul_div_cancel hh
  simpa [Rat.pow_succ] using h1

theorem analyticDifference (h a e : Rat) (h0 : 0≤h)
    (ha : 0≤a) (he : 0≤e) :
    0≤a*h+e ∧ a*h≤a*h+e := by
  have hh := Rat.mul_nonneg ha h0
  grind

theorem affinePullbackChange (a b c d : Rat) :
    (a*b)*(c*d)=a*c*b*d := by grind

end LQG.Continuum.EPRLAcousticPlacementWard
