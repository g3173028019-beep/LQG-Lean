import LQG.Continuum.EPRLNativeCommonCoherentLift

namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeGramDefect (act_matrix_sub)
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Matrix
open scoped Matrix ComplexConjugate BigOperators
set_option maxHeartbeats 250000

theorem normalProjector_opposite (n:Fin 3→ℝ):
    normalProjector (fun k=>-n k)=1-normalProjector n := by
  have h:pauliNormal (fun k=>-n k)= -pauliNormal n := by
    unfold pauliNormal
    simp only [ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  unfold normalProjector
  rw [h]
  module

/-- The original physical reverse spinor is the complement of the
same coherent projector, not a second chosen phase. -/
theorem projected_opposite_dual (n:Fin 3→ℝ) (z:Spinor):
    act (normalProjector (fun k=>-n k)) (dualBack z)=
      dualBack (act (normalProjector n) z) := by
  have h : act (1-normalProjector n) (antipode z)=antipode (act (normalProjector n) z) := by
    rw [act_matrix_sub,unit_action,hermitian_antipode _ (normalProjector_hermitian n),
      normalProjector_trace]
    simp [scale]
  have hD (w : Spinor) : dualBack w= -antipode w := by
    apply Prod.ext <;> simp [dualBack,antipode]
  have hneg (M:Mat2) (w:Spinor) : act M (-w)= -act M w := by
    apply Prod.ext <;> simp [act] <;> ring
  rw [normalProjector_opposite,hD,hD,hneg,h]

lemma unitRay_opposite_dual (z:Spinor):
    EPRLOriginalSpinAction.unitRay (dualBack z)=dualBack (EPRLOriginalSpinAction.unitRay z) := by
  have hs:sizeSq (dualBack z)=sizeSq z := by
    rw [←sizeSq_antipode,dualBack_physical]
  unfold EPRLOriginalSpinAction.unitRay
  rw [hs]
  apply Prod.ext <;> simp [dualBack,scale,map_mul,map_inv₀,Complex.conj_ofReal] <;> ring

/-- Actual opposite coherent lift in the common reference chart.
The reference reverse phase is exactly preserved by the shared
normal construction. In particular all four face lifts can use
one common intrinsic rest frame and opposite bra/ket orientation. -/
theorem common_coherent_lift_opposite (n:Fin 3→ℝ) (u0:Spinor):
    commonCoherentLift (fun k=>-n k) (dualBack u0)=
      dualBack (commonCoherentLift n u0) := by
  unfold commonCoherentLift
  rw [projected_opposite_dual,unitRay_opposite_dual]

#print axioms common_coherent_lift_opposite
end
end LQG.Continuum.EPRLNativeCommonCoherentLift
