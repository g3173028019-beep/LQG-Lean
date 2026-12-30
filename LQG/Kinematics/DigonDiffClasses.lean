import LQG.Kinematics.DigonGram
/-! Diffeomorphism types and left cosets for two-carrier spin networks.
These are computed for the whole spatial group already implemented in
mixed analytic AL; there is no transitivity or normality assumption. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL MeasureTheory Set
open Symmetry (G)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
@[ext] structure Foot where
  s:Set Inc
instance:MulAction G Foot where
  smul F B:=⟨Symmetry.incident F '' B.s⟩
  one_smul B:=by apply Foot.ext;change Symmetry.incident 1 '' B.s=B.s;rw [show Symmetry.incident 1=id from funext Symmetry.incident_one,image_id]
  mul_smul F K B:=by
    apply Foot.ext;change Symmetry.incident (F*K) '' B.s=Symmetry.incident F '' (Symmetry.incident K '' B.s)
    rw [image_image];exact congrArg (fun f:Inc→Inc=>f '' B.s) (funext (fun i=>(Symmetry.incident_mul F K i).symm))
def foot (L:Lens):Foot:=⟨shape L⟩
theorem foot_push (F:G) (L:Lens):foot (push F L)=F•foot L:=Foot.ext (shape_push ..)
def classOf (L:Lens):Quotient (MulAction.orbitRel G Foot):=Quotient.mk _ (foot L)
abbrev TypeOf:=Set.range classOf
def kind (L:Lens):TypeOf:=⟨classOf L,mem_range_self L⟩
theorem same_kind (L K:Lens):kind L=kind K ↔ ∃F:G,foot (push F L)=foot K:=by
  constructor
  · intro h
    have e:classOf K=classOf L:=congrArg Subtype.val h.symm
    obtain ⟨F,p⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
    exact ⟨F,(foot_push ..).trans p⟩
  · rintro ⟨F,h⟩;apply Subtype.ext;apply Eq.symm;apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr ⟨F,(foot_push ..).symm.trans h⟩
abbrev Stab (L:Lens):Subgroup G:=MulAction.stabilizer G (foot L)
abbrev Q (L:Lens):=G ⧸ Stab L
def position (L:Lens) (q:Q L):Foot:=MulAction.ofQuotientStabilizer G (foot L) q
theorem position_inj (L:Lens):Function.Injective (position L):=MulAction.injective_ofQuotientStabilizer G (foot L)
theorem position_mk (L:Lens) (F:G):position L (QuotientGroup.mk F)=foot (push F L):=(foot_push ..).symm
theorem exists_position (L K:Lens): (∃q:Q L,position L q=foot K) ↔ kind L=kind K:=by
  constructor
  · rintro ⟨q,h⟩;apply (same_kind ..).mpr;refine ⟨q.out,?_⟩;rw [←position_mk,QuotientGroup.out_eq',h]
  · intro h;obtain ⟨F,e⟩:=(same_kind ..).mp h;exact ⟨QuotientGroup.mk F,(position_mk ..).trans e⟩
theorem is_actual_stabilizer (L:Lens) (j:ℕ) (F:G):F∈Stab L ↔ Symmetry.fixedUnitary F (ket j L)=ket j L:=by
  rw [stabilizer];change F•foot L=foot L ↔ _;exact Foot.ext_iff
def moved (m:ℕ) (L:Lens) (q:Q L):SpinChart.fixed:=ket m (push q.out L)
theorem index_out (L:Lens) (q:Q L):foot (push q.out L)=position L q:=by rw [←position_mk,QuotientGroup.out_eq']
theorem from_actual (m:ℕ) (L:Lens) (F:G):moved m L (QuotientGroup.mk F)=Symmetry.fixedUnitary F (ket m L):=by
  rw [moved,physical_action,equality];refine ⟨rfl,congrArg Foot.s ?_⟩
  exact (index_out L (QuotientGroup.mk F)).trans (position_mk L F)
#print axioms same_kind
#print axioms is_actual_stabilizer
#print axioms from_actual
end LQG.Kinematics.Graph.Curved.Atlas.Digon

