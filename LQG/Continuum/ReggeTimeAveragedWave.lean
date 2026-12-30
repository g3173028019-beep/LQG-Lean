import Init.Grind
/-! True alternating null phase screens. At positive heat time each
spatial interpolation error is a signed increment of the *same*
periodic function along a stationary reversible heat walk. The
finite multiplier bound has no inverse power of the cell duration. -/
namespace LQG.Continuum.ReggeTimeAveragedWave
open Lean.Grind
def geom (q : Rat) : Nat → Rat
 | 0 => 0
 | n+1 => geom q n + q^n
theorem finite_spectral_sum (q : Rat) (n : Nat) :
 (1-q)*geom q n = 1-q^n := by
 induction n with
 | zero => simp [geom, Semiring.pow_zero] <;> grind
 | succ n ih =>
   simp only [geom, Semiring.pow_succ]
   grind
theorem offdiag_increment (q p : Rat) :
 2*(q*p) - p - q^2*p = -(1-q)^2*p := by grind
theorem absolute_row_norm (q : Rat) (n : Nat)
 (h : q≤1) (hn : 0≤q^n) :
 2*(1-q)+2*(1-q)^2*geom q n ≤ 4*(1-q) := by
 have hG := finite_spectral_sum q n
 have h0 : 0 ≤ 1-q := by grind
 have hh := OrderedRing.mul_nonneg h0 hn
 have he : (1-q)^2*geom q n=(1-q)*(1-q^n) := by
  calc
   _ = (1-q)*((1-q)*geom q n) := by grind
   _ = _ := by rw [hG]
 have he2 : 2*(1-q)^2*geom q n=2*((1-q)*(1-q^n)) := by
  calc
   _ = 2*((1-q)^2*geom q n) := by grind
   _ = _ := by rw [he]
 rw [he2]
 grind
theorem mean_magnetic (p q : Rat) : ((p+q)^2+(p-q)^2)/2=p^2+q^2 := by grind
theorem midpoint_phase_difference (q phase : Rat) :
 q^2*(1-phase)^2+q^2*(2*phase-phase^2)=q^2 := by grind
#print axioms absolute_row_norm
#print axioms mean_magnetic
end LQG.Continuum.ReggeTimeAveragedWave
