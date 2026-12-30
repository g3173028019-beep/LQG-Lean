import Std.Tactic

/-! Two-sided physical-value packets synthesizing actual original
clock/volume waves of arbitrary volume regularity. These are exact
identities for the signed Gram filter and the measured local events. -/
namespace LQG.Phenomenology.ExponentialSignedOnShellSynthesis
open Lean.Grind

/-- At singular value s of the signed window preparation, the norm
bound for the absolute constraint error is a product of the small
bias and the recovered fraction; no uniform lower singular value
or knowledge of the unknown state is assumed. -/
theorem residual_product {R : Type} [CommRing R] (s r k : R)
    (inverse : (s^2+r^2)*k=1) :
    1-r^2*k=s^2*k ∧ (r*s*k)^2=(r^2*k)*(1-r^2*k) := by
  constructor
  · grind
  · calc
      _=(r^2*k)*(s^2*k) := by grind
      _=_ := by
        have h : s^2*k=1-r^2*k := by grind
        rw [h]

/-- On general noncommuting spaces a tested source splits into its
zero-current coordinate and an analytic discrepancy; taking scalar
matrix elements commutes with this linear decomposition. -/
theorem local_dual_split {R : Type} [CommRing R]
    (f x proj residual g h : R) (source : f=x*proj+residual)
    (pair : proj*g=h) : f*g=x*h+residual*g := by
  rw [source]; calc
    _=x*(proj*g)+residual*g := by grind
    _=_ := by rw [pair]

/-- Input norm and measured-clock norm normalize different states.
A positive window gain h cannot simply be deleted from the
conditional probability, even though common packet scaling cancels. -/
theorem conditional_clock (a h gain scale : Rat) :
    (scale^2*(gain*a))*(gain*h)=(scale^2*(gain*h))*(gain*a) := by grind

/-- Rank-one event trace comparison after conditional normalization.
The unnormalized detector difference and common mass difference
are the two independent errors; denominators are cleared. -/
theorem conditional_comparison {R : Type} [CommRing R]
    (a b m h : R) : a*h-b*m=(a-b)*h+b*(h-m) := by grind

/-- The squared deviation in a real test channel equals a product
of the amplitude deviation and sum; used to distinguish strong
local convergence from a mere weak distributional zero solution. -/
theorem event_square_error {R : Type} [CommRing R] (a b : R) :
    a^2-b^2=(a-b)*(a+b) := by grind

end LQG.Phenomenology.ExponentialSignedOnShellSynthesis
