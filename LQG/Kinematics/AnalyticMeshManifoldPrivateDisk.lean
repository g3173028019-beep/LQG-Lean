import LQG.Kinematics.AnalyticMeshManifoldPrivateHoods
import LQG.Kinematics.AnalyticMeshTransversePrivateDisk
/-! Construct the separating surface in *one real coordinate chart* of
a general three-manifold. The entire finite graph need not be in that
chart. The level set is only tested where its smearing can act. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}
structure Disk (a:Cell D)(t:R) where
 C:LocalMap S (a.edge.path t) (V R)
 axis:Axis3
 up:Bool
 region:P→Prop
 around:S.hood (a.edge.path t) region
 actual:∀q,region q→C.domain q
 oneSided:∀v,closedRange a.atom.lo a.atom.hi v→region (a.edge.path v)→
   (v<t→orientedLevel axis up (C.coord (a.edge.path t)) (C.coord (a.edge.path v))<0) ∧
   (t<v→0<orientedLevel axis up (C.coord (a.edge.path t)) (C.coord (a.edge.path v)))
 others:∀b∈basisOf D,b.key≠a.key→∀v,closedRange b.atom.lo b.atom.hi v→¬region (b.edge.path v)
def Disk.level {a:Cell D}{t:R}(d:Disk a t)(q:P):R:=orientedLevel d.axis d.up (d.C.coord (a.edge.path t)) (d.C.coord q)
theorem Disk.punctures {a:Cell D}{t:R}(d:Disk a t)(v:R)(bound:closedRange a.atom.lo a.atom.hi v)(reg:d.region (a.edge.path v)):
 d.level (a.edge.path v)=0 ↔ v=t:=by
 constructor
 · intro zero;by_cases same:v=t;exact same
   have c:=d.oneSided v bound reg
   change (v<t→d.level (a.edge.path v)<0) ∧ (t<v→0<d.level (a.edge.path v)) at c
   by_cases p:v<t
   · have l:=c.1 p;grind
   · have h:=c.2 (by grind);grind
 · rintro rfl;dsimp [level,orientedLevel];split <;> grind
theorem local_private_surface (complete:orderComplete R)(ops:HoodOps S)(a:Cell D)(t:R)
 (interior:openRange a.atom.lo a.atom.hi t)(C:LocalMap S (a.edge.path t) (V R))(imm:regularPathAt (C.coord∘a.edge.path) t):
 ∃d:Disk a t,d.C=C:=by
 classical
 obtain ⟨i,s,sn,lim⟩:=imm
 obtain ⟨up,δ,dp,sides⟩:=chooses_sides _ t s sn lim
 obtain ⟨U,uh,self⟩:=own_remote_clear complete ops a.edge a.atom t interior δ dp
 let pt:=a.edge.path t
 let distant:=(basisOf D).filter (fun b=>decide (b.key≠a.key))
 have clear (b:Cell D)(m:b∈distant):∃W:P→Prop,S.hood pt W ∧ ∀v,closedRange b.atom.lo b.atom.hi v→¬W (b.edge.path v):=by
   have ne:b.key≠a.key:=of_decide_eq_true (List.mem_filter.mp m).2
   have endpoints:jointEnds a.atom b.atom:=(D.geometric a.edge a.present b.edge b.present a.atom b.atom).resolve_left
     (fun e=>ne (same_key a.atom b.atom e).symm)
   apply closed_arc_clear complete ops b.edge.path b.edge.continuous _ b.atom.begin0 b.atom.end1
   intro v hv eq;have o:=(endpoints t v (closed_of_open interior) hv eq).1;have lo:=interior.1;have hi:=interior.2;grind
 let index:Type:={b:Cell D//b∈distant}
 let G:=fun b:index=>Classical.choose (clear b.val b.property)
 have specs (b:index):S.hood pt (G b) ∧ ∀v,closedRange b.val.atom.lo b.val.atom.hi v→¬G b (b.val.edge.path v):=
   Classical.choose_spec (clear b.val b.property)
 let W:=fun x=>∀b∈distant.attach,G b x
 have hw:S.hood pt W:=finite_hoods ops pt distant.attach G (fun b _=>(specs b).1)
 let domain:=fun x=>C.domain x ∧ U x ∧ W x
 have hd:S.hood pt domain:=ops.meet pt _ _ C.openHere (ops.meet pt _ _ uh hw)
 refine ⟨⟨C,i,up,domain,hd,fun _ h=>h.1,fun v h n=>sides v (self v h n.2.1),?_⟩,rfl⟩
 intro b hb distinct v hv included
 have mem:b∈distant:=List.mem_filter.mpr ⟨hb,decide_eq_true distinct⟩
 let idx:index:=⟨b,mem⟩
 exact (specs idx).2 v hv (included.2.2 idx (List.mem_attach ..))
#print axioms local_private_surface
#print axioms Disk.punctures
end LQG.Kinematics.AnalyticMesh.AtlasGeom
