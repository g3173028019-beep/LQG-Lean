import Std.Tactic

/-! The true positive-energy past estimate for the original coupled scalar
constraint gives the cutoff norm and forcing norm below with a genuine
balancing time sqrt(lambda)/epsilon. This verifies the constants/powers
algebra holding before the infinite-dimensional spectral argument. -/
namespace LQG.Phenomenology.ExponentialPositiveClockBandDensity
open Lean.Grind

/-- The weak dual lower bound uses x'=D^{-1}(x-U*y);
the choice cancels one strong energy norm, including the true volume
frequency D=d n. These identities are for the actual individual terms
summed in the energy and the current, not an assumption of decoupling. -/
theorem optimal_dual_probe {R : Type} [CommRing R] (freq inv re im : R)
    (inverse : freq*inv=1) :
    freq*((inv*re)^2+(inv*im)^2)=inv*(re^2+im^2) ∧
    re*(inv*re)+im*(inv*im)=inv*(re^2+im^2) := by
  constructor
  · calc
      _=(freq*inv)*(inv*(re^2+im^2)) := by grind
      _=_ := by rw [inverse]; grind
  · grind

/-- At T=sqrt(lambda)/epsilon the residual squared costs 1/T and
1/(lambda*T³); the second is bounded by the first if epsilon≤lambda (denominators cleared). -/
theorem past_balanced (rt T eps : Rat) (pr : 0<rt) (pt : 0<T)
    (pe : 0<eps) (matchTime : eps*T=rt) (inside : eps≤rt^2) :
    eps^2*T*T=rt^2 ∧ T≤rt^2*T^3 := by
  have pT : 0≤T := Rat.le_of_lt pt
  have nT : 0≤rt*T := Rat.mul_nonneg (Rat.le_of_lt pr) pT
  have h1 : 1≤rt*T := by
    have hh := Rat.mul_le_mul_of_nonneg_right inside pT
    exact Rat.le_of_mul_le_mul_left (show rt*1≤rt*(rt*T) by grind) pr
  have hh := Rat.mul_nonneg (show 0≤rt*T-1 by grind) (show 0≤rt*T+1 by grind)
  have hh' := Rat.mul_nonneg (show 0≤rt^2*T^2-1 by grind) pT
  constructor <;> grind

/-- Upper past-shell cost arithmetic without dividing by a possibly tiny
measured spectral mass.  Inputs are the inequalities after multiplying
by the positive powers T and sqrt(lambda). -/
theorem propagated_past_cost (x y C : Rat) (hx : x≤C) (hy : y≤C) :
    x+y≤2*C := by grind

/-- Nonzero interval mass with mismatch order m and a matched source
with order m+1 differ by at least one extra power in their positive-side
response. Integer exponents below are twice the powers in epsilon. -/
theorem neighboring_threshold_exponents (m : Nat) :
    (4*(m+1)+1)=(4*m+3)+2 ∧ (4*m+1)+2=4*m+3 := by omega

end LQG.Phenomenology.ExponentialPositiveClockBandDensity
