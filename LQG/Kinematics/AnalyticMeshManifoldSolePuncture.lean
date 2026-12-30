import LQG.Kinematics.AnalyticMeshManifoldPulseGraph
/-! A private cooriented spatial disk selects *exactly one actual geometric
edge*, even if the graph was obtained from duplicated or reversed paths.
The witnesses are proper interior points, not vertex intersections. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
attribute [local instance] Classical.propDecidable
def Disk.hits (d:Disk a t)(b:Cell D):Prop:=∃z,b.key z ∧ d.region z ∧ d.level z=0
theorem Disk.physical_hit (ops:HoodOps S)(d:Disk a t)(inside:openRange a.atom.lo a.atom.hi t)(b:Cell D)(pres:b∈basisOf D):
 d.hits b ↔ b.key=a.key:=by
 constructor
 · rintro ⟨x,hx,rx,_⟩;by_cases e:b.key=a.key;exact e
   obtain ⟨s,hs,rfl⟩:=hx;exact False.elim (d.others b pres e s hs rx)
 · intro eq;refine ⟨a.edge.path t,?_,ops.here _ _ d.around,d.regular_origin⟩
   rw [eq];exact ⟨t,closed_of_open inside,rfl⟩
theorem Disk.single_point (ops:HoodOps S)(d:Disk a t)(inside:openRange a.atom.lo a.atom.hi t)(z:P):
 (a.key z ∧ d.region z ∧ d.level z=0) ↔ z=a.edge.path t:=by
 constructor
 · rintro ⟨⟨s,hs,rfl⟩,rs,zero⟩;rw [(d.punctures s hs rs).1 zero]
 · rintro rfl;exact ⟨⟨t,closed_of_open inside,rfl⟩,ops.here _ _ d.around,d.regular_origin⟩
private theorem list_private {A K:Type}(key:A→K)(target:K)(hit:A→Prop)(xs:List A)
 (uniq:(xs.map key).Nodup)(cover:∀b∈xs,hit b↔key b=target):
 ((xs.filter (fun b=>decide (hit b))).map key)=if target∈xs.map key then [target] else []:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  have no: key x∉xs.map key ∧ (xs.map key).Nodup:=List.nodup_cons.mp uniq
  have hz:=cover x (by simp)
  have rest:=ih no.2 (fun b hb=>cover b (List.mem_cons_of_mem _ hb))
  by_cases h:key x=target
  · have yes:=hz.2 h
    have absent:target∉xs.map key:=h ▸ no.1
    simp [yes,h,rest,absent]
  · have neg:¬hit x:=fun yes=>h (hz.1 yes)
    simp [neg,rest,Ne.symm h]
theorem Disk.sole_puncture (ops:HoodOps S)(d:Disk a t)(inside:openRange a.atom.lo a.atom.hi t):
 ((basisOf D).filter (fun b=>decide (d.hits b))).map Cell.key=[a.key]:=by
 rw [list_private Cell.key a.key d.hits _ (distinguished D) (d.physical_hit ops inside)]
 simp [represents D a]
#print axioms Disk.sole_puncture
#print axioms Disk.single_point
end LQG.Kinematics.AnalyticMesh.AtlasGeom

