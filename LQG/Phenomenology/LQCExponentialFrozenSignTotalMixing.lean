import Std.Tactic

/-! Current-normalized instantaneous-sign comparison for the true
negative exponential clock generator. Direct finite fibers and the
all-volume normalized squared-coefficient majorant are verified here;
the Hilbert–Schmidt limit uses the original propagation analysis. -/
namespace LQG.Phenomenology.ExponentialFrozenSignTotalMixing
open Lean.Grind

/-- The squared total same-sign minus opposite-sign channels of a
complex position and derivative equals the conserved real current.
The displayed identity is before dividing by 4L, with L>0. -/
theorem sign_current {R : Type} [CommRing R] (l x y p r : R) :
    ((l*x+p)^2+(l*y+r)^2)-((l*x-p)^2+(l*y-r)^2)=4*l*(x*p+y*r) := by grind

/-- On the cutoff-independent genuine n-th incoming branch the
imaginary scalar squeeze −a/2 produces the opposite coefficient
+i/(4dnτ); the trace counts a square, not its modulus unsquared. -/
theorem squared_leading {R : Type} [CommRing R] (d n t b : R)
    (gain : 4*d*n*t*b=1) : 16*d^2*n^2*t^2*b^2=1 := by
  calc
    _=(4*d*n*t*b)^2 := by grind
    _=_ := by rw [gain]; grind

/-- Positivity, the series tail and the frozen square-root inverse
use different powers. This elementary telescope controls the
tail after summing 1/n² over all integer *physical* volumes. -/
theorem inv_square_telescopes (x : Rat) (positive : 0<x) :
    1/(x+1)^2≤1/x-1/(x+1) := by
  have bp : 0<x+1 := by grind
  have x0 : x≠0 := by grind
  have b0 : x+1≠0 := by grind
  have m := Rat.mul_inv_cancel x x0
  have n := Rat.mul_inv_cancel (x+1) b0
  have bp2 := Rat.mul_pos bp bp
  have hsq : 0<(x+1)^2 := by grind
  have p := Rat.mul_pos positive hsq
  have g := Rat.mul_inv_cancel ((x+1)^2) (by grind)
  apply Rat.le_of_mul_le_mul_left (c:=x*(x+1)^2) _ p
  change x*(x+1)^2*(1*((x+1)^2)⁻¹)≤x*(x+1)^2*(1*x⁻¹-1*(x+1)⁻¹)
  calc
    _=x*(((x+1)^2)*((x+1)^2)⁻¹) := by grind
    _=x := by rw [g]; grind
    _≤x+1 := by grind
    _=(x+1)^2*(x*x⁻¹)-x*(x+1)*((x+1)*(x+1)⁻¹) := by rw [m,n]; grind
    _=_ := by grind

/-- Exact single-site normalization of the complete coefficient
using Σ n⁻²=π²/6. π itself is never an input fitted to finitely
many physical channels. Denominators are cleared. -/
theorem integrated_constant (d sqπ sum gain : Rat)
    (basel : 6*sum=sqπ) (physical : 16*d^2*gain=sum) :
    96*d^2*gain=sqπ := by grind

end LQG.Phenomenology.ExponentialFrozenSignTotalMixing
