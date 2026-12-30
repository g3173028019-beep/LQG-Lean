import LQG.Continuum.EPRLNativeClosureTransport
import LQG.Continuum.EPRLNativeSmoothEigenPhase

/-! Actual coherent Hopf lift of the physical normalized tetra shape
chart in its COMMON reference rest coordinates. The same chosen
reference spinor is projected onto the actual recovered Pauli normal;
no independent microscopic phase is fitted to each incident simplex. -/
namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeClosureTransport (bloch_pauli_expansion)
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLNativeGramDefect (act_matrix_mul)
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Matrix Filter
open scoped Topology Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 400000

def pauliNormal (n:Fin 3→ℝ):Mat2:=∑ k:Fin 3,(n k:ℂ) • LightlikePort.pauli k
def normalProjector (n:Fin 3→ℝ):Mat2:=(1/2:ℂ) • ((1:Mat2)+pauliNormal n)

theorem normalProjector_hermitian (n:Fin 3→ℝ):
    (normalProjector n)ᴴ=normalProjector n := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [normalProjector,pauliNormal,Fin.sum_univ_three,LightlikePort.pauli,
      Matrix.conjTranspose_apply,Complex.star_def,Matrix.smul_apply] <;> ring

theorem normalProjector_trace (n:Fin 3→ℝ): (normalProjector n).trace=1 := by
  simp [normalProjector,pauliNormal,Fin.sum_univ_three,LightlikePort.pauli,
    Matrix.trace_fin_two,Matrix.smul_apply]

/-- This is the actual rank-one physical spin projector, since
the reconstructed coherent rest normal is a unit spatial vector. -/
theorem normalProjector_idempotent (n:Fin 3→ℝ)
    (hn:∑ k:Fin 3,(n k)^2=1):
    normalProjector n * normalProjector n=normalProjector n := by
  simp only [Fin.sum_univ_three] at hn
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [normalProjector,pauliNormal,Fin.sum_univ_three,LightlikePort.pauli,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Complex.mul_re,Complex.mul_im] <;>
    nlinarith

theorem normalRead_pauliNormal (n:Fin 3→ℝ) (k:Fin 3):
    normalRead k (pauliNormal n)=n k := by
  fin_cases k <;>
    simp [normalRead,pauliNormal,Fin.sum_univ_three,LightlikePort.pauli,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,Matrix.smul_apply,
      Complex.mul_re,Complex.mul_im]

theorem normalProjector_reference (u:Spinor) (hu:sizeSq u=1):
    normalProjector (fun k=>boundaryAxis k u)=rayMatrix u := by
  unfold normalProjector pauliNormal
  rw [←bloch_pauli_expansion u hu,blochMatrix,hu,ofReal_one,div_one]
  module

/-- Any unit eigenspinor of this true rank-one projector reads
the original specified three Pauli normal coordinates. -/
theorem coherent_normal_readback (n:Fin 3→ℝ) (u:Spinor) (hu:sizeSq u=1)
    (he:act (normalProjector n) u=u) :
    ∀ k,boundaryAxis k u=n k := by
  have hRay:normalProjector n=rayMatrix u := by
    apply act_ext_basis (unit_nonzero hu)
    · rw [he,ray_action,herm_self_size,hu,ofReal_one]
      simp [scale]
    · rw [hermitian_antipode _ (normalProjector_hermitian n),normalProjector_trace,he,
        ray_action,ray_complement]
      simp [scale] <;> rfl
  have hBloch:blochMatrix u=pauliNormal n := by
    rw [blochMatrix,hu,ofReal_one,div_one,←hRay]
    unfold normalProjector
    module
  intro k
  exact (read_bloch k hu).symm.trans ((congrArg (normalRead k) hBloch).trans (normalRead_pauliNormal n k))


#print axioms normalProjector_idempotent
#print axioms normalProjector_reference
#print axioms coherent_normal_readback
end
end LQG.Continuum.EPRLNativeCommonCoherentLift
