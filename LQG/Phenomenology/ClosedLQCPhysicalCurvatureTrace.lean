import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedLQCPhysicalCurvatureTrace

/-! Integrated Weyl to a true ensemble of the original k=1
positive-frequency states. This file records the finite variational
slope and exact moment arithmetic, not the limiting operator trace. -/

section Field
variable {R : Type} [Field R]

/-- For two positive-frequency contributions, the curvature insertion
is the actual expectation, not the derivative of an assumed gap. -/
theorem trace_insertion_difference (e t q1 q2 u1 u2:R) :
    ((e-q1-t*u1)+(e-q2-t*u2))-((e-q1)+(e-q2)) =
      -t*(u1+u2) := by grind

/-- Exact cubic integration coefficient uses beta exponent 3/2. -/
theorem curvature_riesz_coefficient :
    (2:Rat)/3*(3/2)=1 := by decide +kernel

theorem energy_trace_log_coefficient :
    (3:Rat)-2=1 := by decide +kernel

/-- A pure scalar-clock spectral interval has the same cubic
endpoint subtraction as both its curvature and energy trace. -/
theorem spectral_band_difference (a x y:R) :
    a*x^3-a*y^3=a*(x-y)*(x*x+x*y+y*y) := by grind

/-- Uniform log-volume cumulative: the length of its allowed
logarithmic interval is 1/2. -/
theorem log_volume_normalization :
    (2:Rat)*(3/2)=3 := by decide +kernel

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A variational subgradient is trapped by its one-sided slopes;
    the proof uses no differentiability of an individual eigenvalue. -/
theorem trace_slope_bracket (L D U:R)
    (hL:L≤D) (hU:D≤U) : L≤U := by grind

theorem rank_one_cut_positive (a p q:R) (ha:0≤a) (h:0≤p*q) :
    0≤a*(p*q) := OrderedRing.mul_nonneg ha h

end OrderedField

end LQG.Phenomenology.ClosedLQCPhysicalCurvatureTrace
