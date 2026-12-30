import LQG.Kinematics.IntrinsicDiffPacketInner
import LQG.Kinematics.IntrinsicRiggingDomain
/-! Gauss plus every global real-analytic spatial diffeomorphism on the
line-generated AL theory of spatial ℝ³. The normalized stabilizer/coset
form is positive on a dense faithful domain of true Gauss vectors. Its
null packets and completed image are explicit; no Hamiltonian constraint
or path class beyond the specified analytic line arcs is presumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set MeasureTheory Finset
open scoped Pointwise InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def rig:tests→ₗ[ℂ]Physical:=reduce.comp analyse
def form (u v:tests):ℂ:=countForm (coeff u) (coeff v)
theorem by_cosets (u v:tests):form u v=inner ℂ (rig u) (rig v):=physical _ _
theorem positive (u:tests):0≤(form u u).re:=by rw [by_cosets];exact inner_self_nonneg (𝕜:=ℂ) (x:=rig u)
theorem nullspace (u:tests):form u u=0 ↔ ∀o:Class,∑m∈(coeff u).support,(if cls m=o then (coeff u) m*amp m else 0)=0:=null _
theorem invariant (F:Diff) (u:tests):rig (carried F u)=rig u:=by
  change reduce (coeff (carried F u))=reduce (coeff u);rw [coeff_carried];exact reduced_move F _
theorem orbit_difference (F:Diff) (u:tests):rig (carried F u)-rig u=0:=by rw [invariant,sub_self]
def physicalGauss:Submodule ℂ Physical:=rig.range.topologicalClosure
instance:CompleteSpace physicalGauss:=rig.range.isClosed_topologicalClosure.completeSpace_coe
def quotientImage (v:tests):physicalGauss:=⟨rig v,rig.range.le_topologicalClosure ⟨v,rfl⟩⟩
theorem completed_inner (u v:tests):form u v=inner ℂ (quotientImage u) (quotientImage v):=by_cosets _ _
theorem completion:DenseRange quotientImage:=by
  intro w;rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image];change w.val∈closure (Subtype.val '' Set.range quotientImage)
  have h:Subtype.val '' Set.range quotientImage=(LinearMap.range rig:Set Physical):=by
    ext x;constructor;rintro ⟨_,⟨v,rfl⟩,rfl⟩;exact ⟨v,rfl⟩;rintro ⟨v,rfl⟩;exact ⟨quotientImage v,⟨v,rfl⟩,rfl⟩
  rw [h];exact w.property
#print axioms by_cosets
#print axioms nullspace
#print axioms invariant
#print axioms completion
end LQG.Kinematics.Graph.AnalyticLines.Orbits
