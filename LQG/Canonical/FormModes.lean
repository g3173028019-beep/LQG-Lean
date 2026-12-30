import LQG.Canonical.FormSpectral
import Mathlib.Analysis.InnerProductSpace.l2Space
/-! Orthogonal, strongly complete resolution of the compact inverse of
the form Hamiltonian, in its original Hilbert space. The eigenvalues are
used as genuine spectral indices; the zero block is trivial. -/
namespace LQG.Canonical.FormOperator
noncomputable section
open scoped InnerProductSpace
variable {D H:Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev block(d:Data D H)(μ:ℂ):Submodule ℂ H:=Module.End.eigenspace (B d).toLinearMap μ
theorem closed_block(d:Data D H)(μ:ℂ):IsClosed (block d μ:Set H):=by
  have e:(block d μ:Set H)={x|B d x=μ •x}:=Set.ext fun _=>Module.End.mem_eigenspace_iff
  rw [e];exact isClosed_eq (B d).continuous (continuous_const.smul continuous_id)
def blockComplete(d:Data D H)(μ:ℂ):CompleteSpace (block d μ):=(closed_block d μ).completeSpace_coe
attribute [local instance] blockComplete
theorem resolution(d:Data D H):IsHilbertSum ℂ (fun μ:ℂ=>block d μ) (fun μ=>(block d μ).subtypeₗᵢ):=by
  apply IsHilbertSum.mkInternal _ (positive d).isSymmetric.orthogonalFamily_eigenspaces
  rw [←Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (T:=B d) (compact d) (positive d).isSymmetric,
    Submodule.bot_orthogonal_eq_top]
def modes(d:Data D H):H≃ₗᵢ[ℂ]lp (fun μ:ℂ=>block d μ) 2:=(resolution d).linearIsometryEquiv
theorem modes_single(d:Data D H){μ:ℂ}(u:block d μ):(modes d).symm (lp.single 2 μ u)=(u:H):=by
  exact (resolution d).linearIsometryEquiv_symm_apply_single u
theorem mode_eigen(d:Data D H){μ:ℂ}(u:block d μ)(h:μ≠0):(u:H)∈eig d (μ⁻¹-1):=
  resolvent_eigen d h (Module.End.mem_eigenspace_iff.mp u.property)
theorem zero_mode(d:Data D H)(u:block d 0):(u:H)=0:=by
  have e:=Module.End.mem_eigenspace_iff.mp u.property
  rw [zero_smul] at e;exact (inj d) (e.trans (map_zero (B d)).symm)
#print axioms resolution
#print axioms mode_eigen
end
end LQG.Canonical.FormOperator
