import Std

/-! Physically captured nonradial observers in the actual AOS transition.
Exact frame contractions and radial normalization algebra; the smooth
metric, geodesic existence and macroscopic scaling are analytical. -/
namespace LQG.Phenomenology.AOSParallelTidalObserver
open Std Lean.Grind

theorem parallel_screen_contraction (a b u v w : Rat)
    (h : u=1+v+w) :
    -2*a*u+b*w = -2*a*(1+v)+w*(b-2*a) := by grind

theorem radial_lapse_cancellation (h dh c n : Rat)
    (hn : n=h+c) (hd : dh=2*(1-h*h)) :
    h*h+dh-h*n=2-2*h*h-h*c := by grind

theorem screen_profile (h c n : Rat) (hn : n=h+c/2) :
    -(h*h+2*(1-h*h)-h*n)+h*h=3*h*h-2+h*c/2 := by grind

theorem area_gap_scale (m d z n : Rat)
    (hz : m*m*d*d*d=z) (hn : n=m*m*d*d*d/2) :
    2*n=z := by grind

/-- A finite explicit algebraic negative pulse bound near the exact
transition; no large-frame curvature assumption is made. -/
theorem pulse_bracket (h c : Rat)
    (hh : -1/4≤h ∧ h≤1/4) (hc : -1/16≤c ∧ c≤1/16) :
    3*h*h-2+h*c/2 < -(3/2) := by
  have hh₁ := Rat.mul_nonneg (show 0≤1/4-h by grind) (show 0≤1/4+h by grind)
  have hc₁ := Rat.mul_nonneg (show 0≤1/16-c by grind) (show 0≤1/16+c by grind)
  have hcs := Rat.mul_nonneg (show 0≤1/4-h by grind) (show 0≤1/16+c by grind)
  have hcs₂ := Rat.mul_nonneg (show 0≤1/4+h by grind) (show 0≤1/16-c by grind)
  grind

end LQG.Phenomenology.AOSParallelTidalObserver
#print axioms LQG.Phenomenology.AOSParallelTidalObserver.parallel_screen_contraction
#print axioms LQG.Phenomenology.AOSParallelTidalObserver.screen_profile
