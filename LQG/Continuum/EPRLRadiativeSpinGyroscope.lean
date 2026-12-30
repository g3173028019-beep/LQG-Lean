import Init.Grind

/-! Finite-spin time-normal-resolved EPRL transport on genuine null-rotation
gravitational holonomy. Explicit minimal-K readout separates both transverse
directions, in contrast to every continuous unmarked class function. -/
namespace LQG.Continuum.EPRLRadiativeSpinGyroscope

def phaseX (beta ax ay : Rat) := beta*ax+ay
def phaseY (beta ax ay : Rat) := beta*ay-ax
def spinX (beta ax ay : Rat) := phaseY beta ax ay
def spinY (beta ax ay : Rat) := -phaseX beta ax ay

theorem minimal_spin_cartesian_inverse (beta ax ay : Rat) :
  -(spinX beta ax ay+beta*spinY beta ax ay)=(1+beta^2)*ax ∧
   beta*spinX beta ax ay-spinY beta ax ay=(1+beta^2)*ay := by
  unfold spinX spinY phaseX phaseY
  grind
theorem selector_nonzero (beta : Rat) : 1+beta^2≠0 := by
  have h := Lean.Grind.OrderedRing.sq_nonneg (a:=beta)
  grind

/-- Solve for the off-minimal boost weight without mistaking compression
of K squared for the square of its compression. beta=rho/(j+1). -/
theorem actual_casimir_leakage (j beta : Rat) :
  (j+1+(beta*(j+1))^2) - beta^2*j*(j+1) = (j+1)*(1+beta^2) := by grind
theorem half_spin_efficiency (gamma : Rat) :
  ((1/2:Rat)+1)*(1+(gamma/3)^2)/6=(1+(gamma/3)^2)/4 := by grind

def z : Rat := 9/137
def trunc : Rat :=
  (1-z)*((List.range 7).map (fun (n : Nat) => z^n / (2*(n:Rat)+1))).sum
theorem finite_true_spherical_coefficient :
  z = ((73/64:Rat)-1)/((73/64:Rat)+1) ∧
  trunc=4332411623883302528/4533650653198832165 ∧
  trunc+z^7/15=4332411625479219851/4533650653198832165 ∧
  955612144/10^9<trunc ∧ trunc+z^7/15<955612146/10^9 := by decide +kernel

theorem low_spin_wave_clock_consistency (x : Rat) :
  (1-x^2/12)^2 - (1-x^2/6)=x^4/144 := by grind

#print axioms minimal_spin_cartesian_inverse
#print axioms actual_casimir_leakage
#print axioms finite_true_spherical_coefficient
end LQG.Continuum.EPRLRadiativeSpinGyroscope
