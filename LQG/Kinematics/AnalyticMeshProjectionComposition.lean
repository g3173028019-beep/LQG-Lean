import LQG.Kinematics.AnalyticMeshProjectionOperator
/-! True functoriality of analytic-graph holonomy projection. Three
levels of non-uniform physical cuts give the *identical* nonabelian
coarse connection whether projected in one or two steps. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
def graft {f:R→V R}{m M:List (V R)}(grow:(e:Atom f m)→Tree f M e.lo e.hi){l h:R}:Tree f m l h→Tree f M l h
 | .leaf e=>grow e
 | .join L H=>.join (graft grow L) (graft grow H)
theorem read_graft {f:R→V R}{m M:List (V R)}(grow:(e:Atom f m)→Tree f M e.lo e.hi)(W:Atom f M→Spin R)
 {l h:R}(T:Tree f m l h):readTree W (graft grow T)=readTree (fun e=>readTree W (grow e)) T:=by
 induction T with
 | leaf e=>rfl
 | join L H a b=>simp only [readTree,graft,a,b]
theorem read_congr {f:R→V R}{m:List (V R)}(A B:Atom f m→Spin R){l h:R}(T:Tree f m l h)
 (on:∀e∈leaves T,A e=B e):readTree A T=readTree B T:=by
 induction T with
 | leaf a=>exact on a (by simp [leaves])
 | join L H li hi=>
   have l:=li (fun e h=>on e (List.mem_append.mpr (.inl h)))
   have r:=hi (fun e h=>on e (List.mem_append.mpr (.inr h)))
   simp only [readTree,l,r]
theorem successive_physical_projections (complete:orderComplete R){m M N:List (V R)}(i:∀x∈m,x∈M)(j:∀x∈M,x∈N)(W:GeometricRead N):
 projectFine i (bare M (projectFine j W))=projectFine (fun x h=>j x (i x h)) W:=by
 funext key;by_cases supported:∃p:Carrier m,imageKey p.atom=key
 · obtain ⟨p,rfl⟩:=supported
   let T:=canonTree i p
   let grow:=fun a:Atom p.f M=>canonTree j ⟨p.f,a,p.embedded,p.continuous⟩
   let U:=graft grow T
   rw [project_at complete i (bare M (projectFine j W)) p T,
       project_at complete (fun x h=>j x (i x h)) W p U]
   unfold carrierRead;congr 1
   rw [show readTree (W.value p.f) U=readTree (fun a=>readTree (W.value p.f) (grow a)) T from read_graft grow _ T]
   apply read_congr;intro a _
   exact coarse_value complete j W ⟨p.f,a,p.embedded,p.continuous⟩ (grow a)
 · simp only [projectFine,dif_neg supported]
theorem identity_on_supported (complete:orderComplete R){m:List (V R)}(A:(V R→Prop)→Spin R)(p:Carrier m):
 projectFine (fun _ h=>h) (bare m A) (imageKey p.atom)=A (imageKey p.atom):=by
 rw [project_at complete (fun _ h=>h) _ p (.leaf p.atom)]
 change chooseDirection _ _ (chooseDirection _ _ (A _))=_
 exact direction_twice .. 
#print axioms successive_physical_projections
#print axioms identity_on_supported
end LQG.Kinematics.AnalyticMesh
