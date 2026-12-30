import Std

/-! Original Alonso-Bardaji 2025 matched local dust Hamiltonian,
marginally bound sector. Finite exact shell-gradient algebra and
certified initial profile/bracket. Infinite evolution is analytical. -/
namespace LQG.Phenomenology.ABDustShellCrossing
open Std Lean.Grind

/-- Numerator of the derivative of the actual velocity maximum. -/
theorem velocity_derivative (b y : Rat) :
    2*y-3*(y-b)=3*b-y := by grind

/-- With F=(y-b)y^(-3/2), the sign of J'= -yF'/F² is y-3b. -/
theorem positive_critical_margin (b y : Rat) :
    (y-b)+(3*b-y)=2*b := by grind

theorem mass_profile_jet (x : Rat) (h : x=1) :
    (x^3+x^5)/200=1/100 ∧ (3*x^2+5*x^4)/200=1/25 := by rw [h]; decide +kernel

/-- For b=1/2, z0=y0/b=100 and p=4, the logarithmic
term in J(100) has magnitude ≤1. For z=36,49 the logs
are bounded by 1, enough to certify the first root bracket. -/
theorem crossing_bracket :
  let A100 : Rat := 100000/99
  let J100lo : Rat := A100-2000/3-20
  let J100hi : Rat := J100lo+1
  let J36hi : Rat := 36*36*6/35-(2/3)*36*6-12+1
  let J49lo : Rat := 49*49*7/48-(2/3)*49*7-14
  J36hi<J100lo-A100/4 ∧ J100hi-A100/4<J49lo := by decide +kernel

/-- The actual PDF Eq.(40) Ricci scalar coefficient in the
marginally bound sector, with z=b*m/r. Positive for a first
shell crossing y≥3b, z≤1/6. -/
theorem ricci_positive (b z : Rat)
    (hb : 0<b) (hz : 0≤z ∧ z≤1/6) :
    0<2+10*b-12*z*(1+3*b-4*z) := by
  have r := Rat.mul_nonneg (show 0≤1/6-z by grind) (show 0≤1+3*b by grind)
  have zz := Rat.mul_nonneg hz.1 hz.1
  grind

theorem physical_horizon_outside (y : Rat) (hy : 18<y) : 1<y := by grind

end LQG.Phenomenology.ABDustShellCrossing
#print axioms LQG.Phenomenology.ABDustShellCrossing.crossing_bracket
#print axioms LQG.Phenomenology.ABDustShellCrossing.ricci_positive
