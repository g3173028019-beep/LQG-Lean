import Init.Grind
/-! A bounded unitary quadratic spin-clock phase rotates the missing
intensity direction of the original fourteen-spin EPRL transition.
The off-shell deficits no longer need the geometric equation as an
input condition. Finite algebra only; the two-lens diffraction proof,
conditioning and local root estimation are analytic. -/
namespace LQG.Continuum.EPRLOffShellClock
open Lean.Grind
/-- Matching one component and the distinct mirrored component detects
that the displaced missing vector is not parallel to the first one. -/
theorem missing_lines_intersect_trivially (n delta x y : Rat)
 (hn : n≠0) (hd : delta≠0) (other : x*n=y*n)
 (clock : x*n=y*(n-delta)) : x=0 ∧ y=0 := by grind
theorem rank_one_visible_gain (k a d : Rat) :
 (-k*d^2)*(-k*a) = k^2*d^2*a := by grind
theorem no_real_chirp_pole (k a b : Rat) (ha : a≠0) :
 (1+k*b)^2+(k*a)^2≠0 := by
 intro hz
 have sqge (z : Rat) : 0 ≤ z^2 := by
  by_cases h : 0 ≤ z
  · have H := OrderedRing.mul_nonneg h h
    grind
  · have H : 0 ≤ -z := by grind
    have HH := OrderedRing.mul_nonneg H H
    grind
 have h1 := sqge (1+k*b)
 have h2 := sqge (k*a)
 have hz2 : (k*a)^2=0 := by grind
 have kk : k*a=0 := by
  by_cases h : k*a=0
  · exact h
  · by_cases hpos : 0 < k*a
    · have H := OrderedRing.mul_pos hpos hpos
      grind
    · have H : 0 < -(k*a) := by grind
      have HH := OrderedRing.mul_pos H H
      grind
 grind
theorem actual_face_clock_numbers :
 104286=6*17381 ∧ (-8*9*104286:Rat)/(17381*512)= -27/32 ∧
 (64*104286:Rat)/(17381^2)=384/17381 := by decide +kernel
theorem observed_secant (x y q e g d : Rat)
 (hx : y=x+d) (hy : q=y*g+e) : q-x*g=d*g+e := by grind
#print axioms missing_lines_intersect_trivially
#print axioms actual_face_clock_numbers
end LQG.Continuum.EPRLOffShellClock
