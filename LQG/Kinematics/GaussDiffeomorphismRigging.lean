import LQG.Kinematics.FlagPhysicalPackets
import LQG.Kinematics.GaussFlagTestDomain
/-! Gauss plus full-atlas spatial diffeomorphism rigging on a dense
domain in the real AL Hilbert space. An actual embedded network is
expanded uniquely; graph symmetries are averaged with their measured
multiplicities; both the zero space and Hilbert completion are specified. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory
open Symmetry (G)
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def synth:Packet→ₗ[ℂ]BankH:=Finsupp.linearCombination ℂ basis
theorem synth_inj:Function.Injective synth:=linearIndependent_iff_injective_finsuppLinearCombination.mp orthonormal.linearIndependent
def observed:gaussTest→ₗ[ℂ]BankH:=test.toLinearMap.comp (SpinChart.fixed.subtype.comp gaussTest.subtype)
theorem has_coeff (u:gaussTest):∃p:Packet,synth p=observed u:=by
  change observed u∈LinearMap.range synth;rw [synth,Finsupp.range_linearCombination];exact u.property
def coeff (u:gaussTest):Packet:=(has_coeff u).choose
theorem synth_coeff (u:gaussTest):synth (coeff u)=observed u:=(has_coeff u).choose_spec
def analyse:gaussTest→ₗ[ℂ]Packet where
  toFun:=coeff
  map_add' u v:=synth_inj (by simp only [map_add,synth_coeff])
  map_smul' z u:=synth_inj (by simp only [map_smul,synth_coeff,RingHom.id_apply])
def rig:gaussTest→ₗ[ℂ]Physical:=reduce.comp analyse
def form (u v:gaussTest):ℂ:=countForm (coeff u) (coeff v)
theorem gauss_form (u v:gaussTest):form u v=inner ℂ (rig u) (rig v):=physical _ _
theorem positive (u:gaussTest):0≤(form u u).re:=by rw [gauss_form];exact inner_self_nonneg (𝕜:=ℂ) (x:=rig u)
theorem zero_iff (u:gaussTest):form u u=0 ↔ ∀o:Class,∑m∈(coeff u).support,
    (if cls m=o then (coeff u) m*amp m else 0)=0:=null _
def transport (F:G) (u:gaussTest):gaussTest:=⟨Symmetry.fixedUnitary F u.val,spatial_stable F u.property⟩
theorem syn_act (F:G) (p:Packet):synth (act F p)=bankU F (synth p):=by
  have e:synth.comp (act F)=(bankU F).toLinearMap.comp synth:=by
    apply Finsupp.lhom_ext;intro i z
    simp [LinearMap.comp_apply,act,synth,permutation]
  exact LinearMap.congr_fun e p
theorem coeff_move (F:G) (u:gaussTest):coeff (transport F u)=act F (coeff u):=by
  apply synth_inj;rw [synth_coeff,syn_act,synth_coeff]
  exact test_equivariant F u.val.val
theorem invariant (F:G) (u:gaussTest):rig (transport F u)=rig u:=by
  change reduce (coeff (transport F u))=reduce (coeff u);rw [coeff_move,reduced_move]
theorem orbit_difference (F:G) (u:gaussTest):rig (transport F u-u)=0:=by rw [map_sub rig,invariant,sub_self]
def gaussPhysical:Submodule ℂ Physical:=(LinearMap.range rig).topologicalClosure
instance:CompleteSpace gaussPhysical:=(LinearMap.range rig).isClosed_topologicalClosure.completeSpace_coe
def physicalImage (u:gaussTest):gaussPhysical:=⟨rig u,(LinearMap.range rig).le_topologicalClosure ⟨u,rfl⟩⟩
theorem inner_completed (u v:gaussTest):form u v=inner ℂ (physicalImage u) (physicalImage v):=gauss_form _ _
theorem complete_image:DenseRange physicalImage:=by
  intro w;rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image];change w.val∈closure (Subtype.val '' Set.range physicalImage)
  have h:Subtype.val '' Set.range physicalImage=(LinearMap.range rig:Set Physical):=by ext x;constructor;rintro ⟨_,⟨v,rfl⟩,rfl⟩;exact ⟨v,rfl⟩;rintro ⟨v,rfl⟩;exact ⟨physicalImage v,⟨v,rfl⟩,rfl⟩
  rw [h];exact w.property
#print axioms gauss_form
#print axioms zero_iff
#print axioms invariant
#print axioms complete_image
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

