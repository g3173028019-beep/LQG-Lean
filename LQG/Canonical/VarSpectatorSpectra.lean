import LQG.Canonical.VarK5Intertwiners
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! Positive intertwiner multiplicity supplies a *volume eigenstate*,
not merely a nonzero Gauss vector. We restrict the signed 012 grasp to
the actual interacting four-leg invariant space; Hermiticity makes its
eigenvalue real and the other three grasps are then fixed by Gauss. -/
namespace LQG.Canonical.VarTetra.Parent.Spectators
noncomputable section
open Matrix Finset
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.FiniteLegGauss LQG.Geometry.SpinParity LQG.Geometry.VertexGaugeFlow
open LQG.Geometry.FourVolumeRegularizations LQG.SpinFoam.Edge
theorem invariant (s:Spins) (w:Ix s→ℂ) (hw:w∈intertwinerSpace s):
    g012 s*ᵥw∈intertwinerSpace s:=by
  have hGauss:gauss (geomLegs s) w:=(group_gauss_iff _ _).mp hw
  apply (group_gauss_iff _ _).2
  intro a
  have comm:=invariant_grasp (geomLegs s) (0,1,2) (fun b=>∑k,geomLegs s k b)
    (fun b i c=>total_br (dim s) (fun k=>localSpin (s k)) (fun k=>local_lie (s k)) i b c) a
  rw [br,sub_eq_zero] at comm
  change (∑k,geomLegs s k a)*ᵥ(grasp (geomLegs s) (0,1,2)*ᵥw)=0
  rw [mulVec_mulVec,comm,←mulVec_mulVec,hGauss a,mulVec_zero]
def block (s:Spins):Module.End ℂ (intertwinerSpace s):=
  (g012 s).mulVecLin.restrict (invariant s)
theorem real_eigen (s:Spins) (hr:0<Module.finrank ℂ (intertwinerSpace s)):
    ∃(c:intertwinerSpace s) (r:ℝ),c.val≠0 ∧ g012 s*ᵥc.val=(r:ℂ) •c.val:=by
  haveI : Nontrivial (intertwinerSpace s):=Module.finrank_pos_iff.mp hr
  obtain ⟨z,hz⟩:=(block s).exists_eigenvalue
  obtain ⟨c,hc⟩:=hz.exists_hasEigenvector
  have hn:c.val≠0:=fun e=>hc.2 (Subtype.ext e)
  have he:g012 s*ᵥc.val=z •c.val:=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hc.1)
  have hf:Module.End.HasEigenvector (g012 s).mulVecLin z c.val:=⟨Module.End.mem_eigenspace_iff.mpr he,hn⟩
  have hs:=(Module.End.hasEigenvalue_of_hasEigenvector hf).mem_spectrum
  rw [Matrix.spectrum_mulVecLin] at hs
  have hh:(g012 s).IsHermitian:=grasp_hermitian _ _ (by unfold distinct;decide) (legs_herm s) (legs_commute s)
  rw [hh.spectrum_eq_image_range] at hs
  obtain ⟨r,_,hr'⟩:=hs
  exact ⟨c,r,hn,by rw [he];congr 1;exact hr'.symm⟩
theorem volume_intertwiner (s:Spins) (hr:0<Module.finrank ℂ (intertwinerSpace s)):
    ∃(c:intertwinerSpace s) (r:ℝ),c.val≠0 ∧ ∀κ:ℝ,
    RSvolume κ s*ᵥc.val=(Real.sqrt (κ^3*(4*|r|)/8):ℂ) •c.val:=by
  obtain ⟨c,r,hn,he⟩:=real_eigen s hr
  exact ⟨c,r,hn,fun κ=>RS_four_eigen κ s c.val r ((group_gauss_iff _ _).mp c.property) he⟩
#print axioms invariant
#print axioms real_eigen
#print axioms volume_intertwiner
end
end LQG.Canonical.VarTetra.Parent.Spectators
