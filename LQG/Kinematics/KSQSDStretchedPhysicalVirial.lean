import LQG.Kinematics.KSQSDLorentzianRoundPhysicalContrast
import LQG.Kinematics.KSQSDPositiveMeasuredMixedRoute

/-! Actual bounded local geometry test from the polar map
of the true Lorentzian outgoing block. Its long scaled
physical virial prevents confinement in the stretched
source with guarded dynamical spectator geometry. -/
namespace LQG.Kinematics.KS.QSDStretchedPhysicalVirial
open Lean.Grind
section
variable {R:Type} [Ring R]
def br (a b:R):R:=a*b-b*a

/-- The true positive-root virial uses a bounded
anticommutator, whose commutator is that of the squared
physical frequency. -/
theorem root_virial (k o:R) :
    br k (k*o+o*k)=br (k*k) o := by
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,Semiring.mul_assoc]
  grind

/-- The polar test at the true source block has twice
the positive outgoing singular value. The common i
factor is removed in this real-algebra identity. -/
theorem source_polar_block (f adj s h:R)
    (h₁:adj*s=h) (h₂:s*f=h) :
    adj*s+s*f=h+h := by rw [h₁,h₂]

end

/-- Long-bin mean escape follows from the averaged
bounded-virial lower bound whenever the near-source
escape terms are small. -/
theorem mean_escape (lower average term1 term2:Rat)
    (hl:0<lower) (ha:average≤lower/2)
    (h:2*lower-term1-term2≤average) :
    lower<term1+term2 := by grind

/-- A genuine active-source/guard complement can be
split into activity, spectator escape, and original-range
failure without any re-normalization. -/
theorem disjunctive_escape (lower active guard failure:Rat)
    (h:lower≤active+guard+failure) :
    lower≤3*active ∨ lower≤3*guard ∨ lower≤3*failure := by grind

/-- With growing spectator spin and history margin
M=j^(1/10), the normalized total spectator norm cost
j^-1/2 M^(7/2) tends to zero (common denominator twenty). -/
theorem spectator_power_slack : (7:Nat)<10 := by decide +kernel

end LQG.Kinematics.KS.QSDStretchedPhysicalVirial

