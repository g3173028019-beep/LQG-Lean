import LQG.Kinematics.CanonicalGeometricLift
import LQG.Kinematics.GeometricEndpointGauge
/-! Exact characterization of the constructed spatial group:
a C¹ spatial homeomorphism preserving oriented one-sided path charts in
both directions admits its unique genuine AL and Gauss action. Neither
an action on generalized connections nor a measure or gauge law is input. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
theorem orientation_of_lift {F:Point≃ₜPoint} {T:Pin.Seed→Pin.Seed} (b:Local F T):Oriented F:=by
  intro c r s;obtain ⟨d,j,br⟩:=b c r s;exact ⟨d,j,br.base,br.image,br.direction⟩
theorem inverse_pair {F:Point≃ₜPoint} {T S:Pin.Seed→Pin.Seed} (b:Local F T) (i:Local F.symm S):S ∘ T=id:=by
  apply unique_identity
  have j:=local_comp b i
  rw [show (F:Point→Point) ∘ F.symm=id from funext F.apply_symm_apply] at j;exact j
theorem member (F:Point≃ₜPoint) (a:ContDiff ℝ 1 F) (i:ContDiff ℝ 1 F.symm)
    (b:Oriented F) (k:Oriented F.symm):F∈GermDiff.spatial:=by
  let T:=lift F (forget b);let S:=lift F.symm (forget k)
  have ht:Local F T:=local_lift b
  have hs:Local F.symm S:=local_lift k
  let ψ:Equiv.Perm Pin.Seed:=⟨T,S,fun z=>congrFun (inverse_pair ht hs) z,fun z=>congrFun (inverse_pair (F:=F.symm) hs ht) z⟩
  let p:GermDiff.Pair:=(F,MulOpposite.op ψ)
  have g:Good p:=⟨a,full_AL F T ht,gauge_forced F T ht,ht⟩
  have v:Good p⁻¹:=⟨i,full_AL F.symm S hs,gauge_forced F.symm S hs,hs⟩
  exact ⟨⟨p,g,v⟩,rfl⟩
theorem member_iff (F:Point≃ₜPoint):F∈GermDiff.spatial ↔
    ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧ Oriented F ∧ Oriented F.symm:=by
  constructor
  · rintro ⟨⟨p,hp⟩,eq⟩;change p.1=F at eq;subst F
    exact ⟨hp.1.smooth,hp.2.smooth,orientation_of_lift hp.1.path,orientation_of_lift (F:=p.1.symm) hp.2.path⟩
  · rintro ⟨a,i,b,k⟩;exact member F a i b k
#print axioms inverse_pair
#print axioms member_iff
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
