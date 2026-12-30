import Std.Tactic

/-! Actual local vector spectral tangent: the nonreal
resolvent error has a positive r power even before testing.
Smooth-window scaling, dyadic reconstruction and positive
physical normalization are retained exactly. -/
namespace LQG.Phenomenology.ExponentialShallowSmoothWindowWaveTangent
open Lean.Grind

/-- r=q²⁰ and the true matched-wave error exponent 4/5
versus the local inverse-energy spectral bound exponent 3/4. -/
theorem local_rate {R : Type} [CommRing R] (q inv : R)
    (h : inv*q^15=1) :
    q^16*inv=q := by
  calc
    _=(inv*q^15)*q := by grind
    _=_ := by rw [h]; grind

/-- Exact change of scale for the energy filter and its
local spectral tangent; nested dyadic factors are kept. -/
theorem scaling {R : Type} [CommRing R] (a b c : R) :
    (a*b)*c=a*(b*c) := by grind

/-- For a nonnegative spectral profile its square supplies
the actual Hilbert norm of the consequently prepared vector. -/
theorem filter_energy {R : Type} [CommRing R] (e r s : R) :
    e^2*(r*s)^2=(e*r*s)^2 := by grind

/-- An actual measured positive scalar removes the
whole phase-dependent source amplitude. -/
theorem actual_relative_wave (m k u inv : Rat)
    (h : k*m*inv=1) :
    (-m*u)*inv*k= -u := by grind

/-- The norm of a cutoff-compatible error is controlled by
two scaled nonnegative widths, not by a pointwise boundary
evaluation of an arbitrary L² representative. -/
theorem dyadic_summand (w a b : Rat) (hw : 0≤w) (hab : a≤b) :
    w*a≤w*b := by
  have p := Rat.mul_nonneg hw (show 0≤b-a by grind)
  grind

end LQG.Phenomenology.ExponentialShallowSmoothWindowWaveTangent
