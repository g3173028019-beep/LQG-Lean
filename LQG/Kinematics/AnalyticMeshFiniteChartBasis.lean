import LQG.Kinematics.AnalyticMeshFluxNaturality
/-! From a finite list of overlapping requested paths to actual distinct
physical random coordinates. Deduplicate by the *closed spatial image*,
retaining a representative with provenance, not by path identifier or by
endpoint pair (two geometrically different paths may have the same ends). -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
structure Input (R:Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] where
 path:R→V R
 embedded:embedding path
 continuous:pathContinuous path
def compatible (ps:List (Input R)):Prop:=∀p∈ps,∀q∈ps,localAlternative p.path q.path
structure Chart (ps:List (Input R)) where
 m:List (V R)
 tree:(p:Input R)→p∈ps→Tree p.path m 0 1
 overlaps:∀p∈ps,∀q∈ps,∀a:Atom p.path m,∀b:Atom q.path m,sameCarrier a b ∨ jointEnds a b
theorem presentation (complete:orderComplete R)(ps:List (Input R))(regular:compatible ps)(wanted:List (V R)):
 ∃D:Chart ps,∀x∈wanted,x∈D.m:=by
 obtain ⟨m,contains,trees,geo⟩:=finite_family complete Input.path ps wanted (fun p _=>p.continuous) (fun p _=>p.embedded) regular
 exact ⟨⟨m,fun p h=>Classical.choice (trees p h),geo⟩,contains⟩
structure Occurrence {ps:List (Input R)}(D:Chart ps) where
 path:Input R
 included:path∈ps
 atom:Atom path.path D.m
def Occurrence.carrier {ps:List (Input R)}{D:Chart ps}(o:Occurrence D):Carrier D.m:=
 ⟨o.path.path,o.atom,o.path.embedded,o.path.continuous⟩
def Occurrence.key {ps:List (Input R)}{D:Chart ps}(o:Occurrence D):V R→Prop:=imageKey o.atom
def occurrences {ps:List (Input R)}(D:Chart ps):List (Occurrence D):=ps.attach.flatMap
 (fun p=>(leaves (D.tree p.val p.property)).map (fun a=>⟨p.val,p.property,a⟩))
theorem found_in_tree {f:R→V R}{m:List (V R)}(T:Tree f m 0 1)(e:Atom f m):e∈leaves T:=by
 obtain ⟨x,h⟩:=midpoint_inside e.lo e.hi e.direction
 obtain ⟨d,mem,hd⟩:=covers T x (on_segment e (closed_of_open h))
 exact (same_atom e d h hd).symm ▸ mem
theorem occurrence_hit {ps:List (Input R)}(D:Chart ps)(p:Input R)(included:p∈ps)(e:Atom p.path D.m):
 (⟨p,included,e⟩:Occurrence D)∈occurrences D:=by
 apply List.mem_flatMap.mpr;refine ⟨⟨p,included⟩,List.mem_attach ..,?_⟩
 exact List.mem_map.mpr ⟨e,found_in_tree _ e,rfl⟩
def reps {A K:Type}(key:A→K):List A→List A
 | []=>[]
 | x::xs=>if key x∈xs.map key then reps key xs else x::reps key xs
theorem reps_keys {A K:Type}(key:A→K)(xs:List A):
 ((reps key xs).map key).Nodup ∧ ∀k,k∈(reps key xs).map key ↔ k∈xs.map key:=by
 induction xs with
 | nil=>simp [reps]
 | cons x xs ih=>
   by_cases seen:key x∈xs.map key
   · rw [reps,if_pos seen];refine ⟨ih.1,?_⟩;intro k;rw [ih.2,List.map_cons]
     constructor
     · exact fun h=>List.mem_cons.mpr (.inr h)
     · intro h;rcases List.mem_cons.mp h with eq|p
       · exact eq.symm ▸ seen
       · exact p
   · rw [reps,if_neg seen,List.map_cons];refine ⟨List.nodup_cons.mpr ⟨fun k=>seen ((ih.2 _).1 k),ih.1⟩,?_⟩
     intro k;rw [List.map_cons,List.mem_cons,List.mem_cons,ih.2]
def basis {ps:List (Input R)}(D:Chart ps):List (Occurrence D):=reps Occurrence.key (occurrences D)
theorem basis_distinct {ps:List (Input R)}(D:Chart ps):((basis D).map Occurrence.key).Nodup:=(reps_keys _ _).1
theorem basis_complete {ps:List (Input R)}(D:Chart ps)(p:Input R)(hi:p∈ps)(e:Atom p.path D.m):
 imageKey e∈(basis D).map Occurrence.key:=(reps_keys _ _).2 _|>.2
   (List.mem_map.mpr ⟨⟨p,hi,e⟩,occurrence_hit D p hi e,rfl⟩)
#print axioms presentation
#print axioms basis_complete
#print axioms basis_distinct
end LQG.Kinematics.AnalyticMesh
