import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockVacuumRadical

/-!
Finite exact coefficient checks for the actual local vacuum radical.
Gaussian covariance, thermodynamic limit and probability distributions are
proved analytically in the companion note, not in this leaf.
-/

section Field
variable {R : Type} [Field R]

/-- Exact centered radical with its original matter coefficient. -/
theorem centered_radical (A M L mean : R) :
    A+M*mean-M*L=A-M*(L-mean) := by grind

/-- Oscillator energy levels: centering L=2N+1 subtracts exactly 2 nbar. -/
theorem oscillator_level_centering (N nbar : R) :
    (2*N+1)-(2*nbar+1)=2*(N-nbar) := by grind

/-- Exact local canonical transformation keeps the diagonal coefficient
    of u_j in q_j = r u_(j+1)-u_j equal to minus one. -/
theorem radial_difference_bracket (r b : R) (h : b=0) :
    r*b-1=-1 := by grind

/-- The deficit complement solving local unexpanded vacuum subtraction
    is c(n²+32)=n² in G=ell_Pl² units. -/
theorem centered_deficit_relation (n c La : R)
    (h1 : n*n*La=16*c) (h2 : c=1-2*La) :
    c*(n*n+32)=n*n := by grind

/-- The two true vacuum moment formulae agree after expressing
    nbar=nu-1/2; denominator-cleared form. -/
theorem oscillator_variance_normalization (m nu : R)
    (h : 2*nu=2*m+1) :
    4*nu*nu-1=4*m*(m+1) := by grind

end Field

/-- Rational endpoint for q=(4-pi)/(4+pi), using pi<22/7 separately. -/
theorem geometric_tail_lower_endpoint :
    ((4:Rat)-22/7)/(4+22/7)=3/25 := by decide +kernel

/-- Rational threshold lower endpoint from pi>3. -/
theorem first_excited_threshold_endpoint :
    (3:Rat)-4/3=5/3 := by decide +kernel

/-- Most favorable exact centering in Eq.32 with n=1 gives c=1/33. -/
theorem planck_mesh_deficit_example :
    (1:Rat)/(1+32)=1/33 := by decide +kernel

/-- For n≤12 and x/l0≤1, replacing pi by its lower bound three
    gives a ratio still below the first-excited radial threshold. -/
theorem fixed_mesh_ratio_bound :
    ((12:Rat)*12+32)/(4*3*3*3) < 5/3 := by decide +kernel

/-- A strict small-ratio lower bound for the unexpanded absolute root
    from the oscillator ground component, squared inside the root. -/
theorem ground_component_radical_endpoint :
    (4:Rat)/(22/7)-1=3/11 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockVacuumRadical
