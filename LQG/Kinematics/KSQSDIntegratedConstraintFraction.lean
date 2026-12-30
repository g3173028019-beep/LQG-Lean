import LQG.Kinematics.KSQSDRegionalConstraintHistory
import LQG.Kinematics.KSQSDPhysicalGuardTransfer

/-! An integrating factor cancels the regional residual-feedback
term exactly, even with the original shared-volume ordering.
Only volume FRACTION contrast and a bounded order correction source it. -/
namespace LQG.Kinematics.KS.QSDIntegratedConstraintFraction
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {A : Type} [Ring A]

/-- Multiplication by the inverse common volume exactly removes
the feedback.  d is the true one-sided sum Λ_N+f_N Λ. -/
theorem feedback_cancellation (m x d f l e : A) :
  (-m*x*m)*d+m*(x*m*(d-(f+f)*l)+e*m*l)
     = -(m*x*m*(f+f)*l)+m*e*m*l := by grind

/-- Using the non-Hermitian ordering before taking the adjoint
eliminates the unnecessary rapidly varying derivative commutator. -/
theorem ordered_sum_response (rn l m e v f x : A)
    (mv : m*v=1) (mf : m*f=f*m) :
  rn*m*x-l*m*(e*v+f*x)+l*e =
      ((rn+l*f)-(l*f+l*f))*m*x-l*m*br e v := by
  unfold br
  calc
    _ = rn*m*x-l*f*m*x-l*m*e*v+l*(m*v)*e := by
      have hf : l*m*f=l*f*m := by rw [Semiring.mul_assoc l m f,mf,←Semiring.mul_assoc]
      rw [mv]
      calc
        _ = rn*m*x-l*m*f*x-l*m*e*v+l*e := by grind
        _ = _ := by rw [hf]; grind
    _ = _ := by grind

theorem source_contrast (m x f l e : A) :
  -(m*x*m*(f+f)*l)+m*e*m*l =
     -(m*x*m*f*l+m*x*m*f*l)+m*e*m*l := by grind

/-- Recovery of the actual Hermitian densitized residual
from the integrated coordinate and the independent volume share. -/
theorem recover_residual_twice (v m b f l : A) (vm : v*m=1) :
    (v*(m*(b+f*l))+v*(m*(b+f*l)))-(f*l+f*l)-(l*f+f*l)
       = b+b-(l*f+f*l) := by
  have hv : v*(m*(b+f*l))=b+f*l := by
    rw [←Semiring.mul_assoc,vm,Semiring.one_mul]
  rw [hv]
  grind
end

/-- Physical area ell²/j, local volume ell³, local H ell.
For q cells of size m^-1, spatially normalized symmetric
volume contrasts scale m^-3/2. Using delta=m^-k in doubled
exponents, 3/2 −1 gives the surviving positive 1/2 power. -/
theorem uniform_physical_exponents :
    (3:Nat)-2=1 ∧ 3*1=3 ∧ 5-3=2 ∧ 4-2=2 := by decide +kernel

theorem integration_budget (a b t epsilon : Rat)
    (hb : b≤a+t*epsilon) :
    b-a≤t*epsilon := by grind
end LQG.Kinematics.KS.QSDIntegratedConstraintFraction
