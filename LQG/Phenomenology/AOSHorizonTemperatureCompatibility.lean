import Std

/-! Finite areal-horizon identities and probe-stress compatibility for
the original AOS effective metric. Surface gravity, analytic parameter
asymptotics and two-dimensional anomaly are proved in the companion. -/
namespace LQG.Phenomenology.AOSHorizonTemperatureCompatibility
open Std Lean.Grind

/-- Equality of the two areal horizon radii is a nontrivial additional
relation, not a consequence of a common Dirac mass. -/
theorem horizon_difference (s q : Rat) :
    s*(1+q*q)-s*s-q*q=(1-s)*(s-q*q) := by grind

theorem equality_criterion (s q : Rat)
    (hs : 0<s ∧ s<1) (he : s*(1+q*q)=s*s+q*q) :
    s=q*q := by
  have hh : (1-s)*(s-q*q)=0 := by grind
  have hne : 1-s≠0 := by grind
  grind

theorem asymmetry_sign (s q : Rat)
    (hs : 0<s ∧ s<1) (hq : q*q<s) :
    0<s*(1+q*q)-s*s-q*q := by
  rw [horizon_difference]
  apply Rat.mul_pos <;> grind

/-- For the 2D conformal probe a fixed chiral constant cannot cancel
both distinct squared surface gravities. -/
theorem no_common_thermal_constant (a b u C : Rat) (hc : C≠0)
    (ha : a≠b) (h₁ : C*u=a) (h₂ : C*u=b) : False := by grind

theorem chiral_mismatch (a b c : Rat) (h : c≠0) :
    c*a-c*b=c*(a-b) := by grind

theorem first_law_defect (q : Rat) :
    (1+q*q)-(1-q*q/3)=4*q*q/3 := by grind

end LQG.Phenomenology.AOSHorizonTemperatureCompatibility
#print axioms LQG.Phenomenology.AOSHorizonTemperatureCompatibility.equality_criterion
#print axioms LQG.Phenomenology.AOSHorizonTemperatureCompatibility.no_common_thermal_constant
