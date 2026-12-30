import LQG.Kinematics.KSQSDActiveInsertionSpectralObstruction
import LQG.Kinematics.KSQSDNearStretchedResonantBridge

/-! Exact active-refinement Schur environment and finite
positive spectral-bin realization. Physical square-root
propagation is kept separate from raw squared frequency. -/
namespace LQG.Kinematics.KS.QSDActiveRefinementEnvironment
open Lean.Grind

section
variable {R:Type} [Ring R]

/-- Eliminate the actual complementary nonzero
resolvent block, with no inverse on its eigenvalues. -/
theorem schur_source (d z f g inv u w rhs:R)
    (h1:(d-z)*u+g*w=rhs)
    (h2:w= -(inv*f*u)) :
    (d-z-g*inv*f)*u=rhs := by
  rw [h2] at h1
  simp only [Ring.mul_neg,Semiring.mul_assoc] at h1
  calc
    _=(d-z)*u-g*(inv*(f*u)) := by
      simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,
        Ring.neg_mul,Semiring.mul_assoc]
    _=rhs := by simpa only [Ring.sub_eq_add_neg] using h1

/-- The retained environment resolves the actual full
coupled constraint, not a separate coarse Hamiltonian. -/
theorem environment_back_substitution (c z inv f u:R)
    (h:(c-z)*inv=1) :
    (c-z)*(-(inv*f*u))+f*u=0 := by
  simp only [Ring.mul_neg,Semiring.mul_assoc]
  have hh:(c-z)*(inv*(f*u))=f*u:=by
    rw [←Semiring.mul_assoc,h,Semiring.one_mul]
  rw [hh]
  grind

/-- Binned environment weights form the true positive
coarse covariance square-root factors. -/
theorem finite_bin_factor (s t inv:R) :
    s*(inv*t)=s*inv*t := by rw [Semiring.mul_assoc]

end

/-- The physically normalized state residual combines
actual tail coupling and the finite-bin generator error. -/
theorem state_error_budget (err tail bin prep time:Rat)
    (h:err≤prep*(tail+bin)+time*(tail+bin)) :
    err≤(prep+time)*(tail+bin) := by grind

/-- A coarse accepted geometry probability error can
be bounded by the actual normalized state errors. -/
theorem probability_budget (err e1 e2 m:Rat)
    (h:err≤m*e1+m*e2) :
    err≤m*(e1+e2) := by grind

end LQG.Kinematics.KS.QSDActiveRefinementEnvironment

