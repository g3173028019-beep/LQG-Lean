import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCMasslessOriginalPositiveVolumeDomainClock

/-! Exact even source row/clock phase and domain weight arithmetic.
The original holomorphic discrete tail and physical volume domain proof
are analytical in the companion note. -/
section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_source_parameter_is_even
    (p aInv nInv chi : R) :
    (-p)^2*aInv*nInv*chi=p^2*aInv*nInv*chi := by grind

theorem even_clock_phase_conflict
    (G1 G2 phase invphase : R)
    (h1:G2=phase*G1) (h2:G2=invphase*G1) :
    (phase-invphase)*G1=0 := by grind

theorem nontrivial_phase_forces_zero
    (G1 G2 phase invphase : R)
    (h1:G2=phase*G1) (h2:G2=invphase*G1)
    (hn:phase≠invphase) :
    G1=0 := by
  have h:=even_clock_phase_conflict G1 G2 phase invphase h1 h2
  grind

theorem finite_domain_weight_split
    (fn psi weight invweight : R)
    (hi:weight*invweight=1) :
    fn*psi=(fn*invweight)*(weight*psi) := by grind

end Field

section Arithmetic
-- The analytic strip can always be narrowed relative to a genuine positive moment.
theorem source_moment_summability_exponent
    (eps delta : Int) (h:2*delta<eps) : -1+2*delta-eps< -1 := by omega

theorem uniform_complex_tail_exponent
    (delta : Int) (h:2*delta<2) : -3+2*delta< -1 := by omega
end Arithmetic

#print axioms even_clock_phase_conflict
#print axioms nontrivial_phase_forces_zero
#print axioms source_moment_summability_exponent
end LQCMasslessOriginalPositiveVolumeDomainClock
