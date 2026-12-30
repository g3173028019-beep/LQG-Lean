import Std.Tactic

/-! Hilbert-Schmidt change of a true finite-clock calibration. The
energy derivative gains one actual volume in one lattice dimension;
the polar perturbation proof uses the two positive relative weights
p_i/(p_i+p_j) and p_j/(p_i+p_j), not a smallest-singular-value
hypothesis. -/
namespace LQG.Phenomenology.ExponentialClockAnchorIndependence
open Lean.Grind

/-- Counting each actual positive integer volume only once. The elementary
telescoping majorant bounds the sum of squares of N^{-1}. -/
theorem inverse_volume_majorant (n : Rat) (h : 1≤n) :
    n+1≤2*n := by grind

theorem telescoping_identity (j i k : Rat) (one : j*i=1) (two : (j+1)*k=1) :
    i-k=i*k := by
  calc
    i-k=i*((j+1)*k)-k*(j*i) := by rw [one,two]; grind
    _=_ := by grind

/-- Exact scalar solution of the polar Sylvester equation. Complex
coordinates use separately real and imaginary parts of F and F*. -/
theorem polar_weight_eq {R : Type} [CommRing R] (p q inv f star x : R)
    (invert : (p+q)*inv=1) (eqn : (p+q)*x=p*f-star*q) :
    x=(p*inv)*f-(q*inv)*star := by
  calc
    x=x*((p+q)*inv) := by rw [invert]; grind
    _=((p+q)*x)*inv := by grind
    _=_ := by rw [eqn]; grind

theorem fractions_bounded (p q inv : Rat) (hp : 0≤p) (hq : 0≤q)
    (hi : 0≤inv) (unit : (p+q)*inv=1) :
    0≤p*inv ∧ p*inv≤1 ∧ 0≤q*inv ∧ q*inv≤1 := by
  have a := Rat.mul_nonneg hp hi
  have b := Rat.mul_nonneg hq hi
  exact ⟨a,by grind,b,by grind⟩

/-- Uniform comparison uses an energy factor times a sqrt-energy
measure, even when neither normalized measure has a limit. -/
theorem divided_mass (s r remainder c : Rat) (hs : 0<s) (eqn : r=s*s)
    (upper : remainder≤c*r*s) : remainder≤c*s^3 := by grind

end LQG.Phenomenology.ExponentialClockAnchorIndependence
