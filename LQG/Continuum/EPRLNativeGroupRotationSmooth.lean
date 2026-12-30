import LQG.Continuum.EPRLNativeGroupRetraction
import LQG.Continuum.EPRLNativeGroupRetractionSmooth
import LQG.Continuum.EPRLOriginalGroupLinearization

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeSelectedRatio
open Complex Matrix Filter Finset
open scoped Matrix Topology BigOperators ComplexConjugate
set_option maxHeartbeats 500000

theorem raw_zero_velocity (s:ℝ):raw 1 (readJet (0:Mat2)) s=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [raw,readJet,h,hi,Matrix.one_apply]

theorem bodyRotation_smooth {X:ℝ→Frame} (hX:∀ i j,ContDiffAt ℝ 2 (fun t=>(X t).val i j) 0) (k:Fin 3):
    ∀ i j,ContDiffAt ℝ 2 (fun t=>bodyRotation (X t) k i j) 0:=by
  let A:ℝ→Frame:=fun t=>adjFrame (X t)
  have hA:∀ i j,ContDiffAt ℝ 2 (fun t=>(A t).val i j) 0:=by
    intro i j
    have h0:ContDiffAt ℝ 2 (fun t=>conj ((X t).val j i)) 0:=Complex.conjCLE.contDiff.contDiffAt.comp 0 (hX j i)
    exact h0
  let C:Mat2:=I • LightlikePort.pauli k
  have hC:∀ i j,ContDiffAt ℝ 2 (fun t:ℝ=>C i j) 0:=fun _ _=>contDiffAt_const
  have hAi : ∀ i j,ContDiffAt ℝ 2 (fun t=>(A t)⁻¹.val i j) 0:=inverse_frame_C2 hA
  have h1:∀ i j,ContDiffAt ℝ 2 (fun t=>((A t)⁻¹.val*C) i j) 0:=matrix_mul_C2 hAi hC
  have h2:∀ i j,ContDiffAt ℝ 2 (fun t=>((A t)⁻¹.val*C*(A t).val) i j) 0:=matrix_mul_C2 h1 hA
  intro i j
  have E:(fun t=>bodyRotation (X t) k i j)=(fun t=>((A t)⁻¹.val*C*(A t).val) i j):=by
    funext t
    unfold bodyRotation conjugate
    rw [inv_inv]
  rw [E]
  exact h2 i j

#print axioms bodyRotation_smooth
end
end LQG.Continuum.EPRLNativeFullChart
