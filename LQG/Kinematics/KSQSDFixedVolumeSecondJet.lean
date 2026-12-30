import LQG.Kinematics.KSQSDBCCMetricAcceleration
import LQG.Kinematics.KSQSDWarpedCMC

/-! Transpose parity of each *two-sided* energy filter separates six
genuine imaginary second-jet controls from all real first currents.
The finite-spin degree argument and the uniform mesh limits are analytic. -/
namespace LQG.Kinematics.KS.QSDFixedVolumeSecondJet
open Lean.Grind

section
variable {R : Type} [Ring R]
variable (rev : R → R) (anti : ∀ x y, rev (x*y)=rev y*rev x)
variable (tau : R → Rat) (cyc : ∀ x y, tau (x*y)=tau (y*x))
variable (inv : ∀ x, tau (rev x)=tau x)
variable (neg : ∀ x, tau (-x)= -tau x)

include anti

theorem even_filter (f b : R) (hf : rev f=f) (hb : rev b=b) :
    rev (f*b*f)=f*b*f := by
  rw [anti, anti, hf, hb]
  grind

theorem odd_filter (f b : R) (hf : rev f=f) (hb : rev b= -b) :
    rev (f*b*f) = -(f*b*f) := by
  rw [anti, anti, hf, hb]
  grind

include cyc inv neg

/-- A real trace readout cannot see a skew density perturbation.
This holds before choosing a particular local spectral value. -/
theorem even_odd_trace_zero (b d : R) (hb : rev b=b) (hd : rev d= -d) :
    tau (b*d)=0 := by
  have h : tau (b*d)= -tau (b*d) := calc
    tau (b*d) = tau (rev (b*d)) := (inv _).symm
    _ = tau ((-d)*b) := by rw [anti, hd, hb]
    _ = tau (-(d*b)) := by congr 1 <;> grind
    _ = -tau (b*d) := by rw [neg, cyc d b]
  grind

end

section
variable {F : Type} [CommRing F]
/-- Extract the relative transverse directional-expansion
acceleration from a LINEAR combination of actual area Gram second
derivatives. There is no square of a fluctuating metric current. -/
theorem compare_gram (theta dtheta b c db dc : F) :
    (2*(dtheta-db)+4*(theta-b)^2)-
      (2*(dtheta-dc)+4*(theta-c)^2)-
      4*((theta-b)^2-(theta-c)^2)= -2*(db-dc) := by grind

/-- Curved CMC data: an old intrinsic holonomy and two proper
derivatives of the younger Gram test the same Ricci difference. -/
theorem differential_curvature (theta b c ddu : F) :
  -2*((ddu-theta*b)-(-ddu-theta*c))-2*theta*(b-c)= -4*ddu := by grind
end
end LQG.Kinematics.KS.QSDFixedVolumeSecondJet
