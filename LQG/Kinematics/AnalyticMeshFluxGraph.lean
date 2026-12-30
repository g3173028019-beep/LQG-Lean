import LQG.Kinematics.AnalyticMeshSurfaceAdaptation
/-! Simultaneous refinement for arbitrarily many spatial embeddings and
analytic flux surfaces. One physical mark list, one graph. Every atom
is wholly tangent/contained, strictly positive on its interior, or
strictly negative there; no transversality or premarked intersections
are imposed. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {I J R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def surfaceAdapted (f:R→V R)(H:V R→R){m:List (V R)}(a:Atom f m):Prop:=
 (∀t,closedRange a.lo a.hi t→H (f t)=0) ∨
 (∀t,openRange a.lo a.hi t→0<H (f t)) ∨ (∀t,openRange a.lo a.hi t→H (f t)<0)
theorem surface_pins (complete:orderComplete R)(f:R→V R)(H:V R→R)(test:levelTest (fun t=>H (f t))):
 ∃ps:List (V R),(∀t,segment t→H (f t)=0) ∨ ∀t,segment t→H (f t)=0→f t∈ps:=by
 rcases contained_or_finite complete (fun t=>H (f t)) test with all|⟨times,_,exactT⟩
 · exact ⟨[],.inl all⟩
 · exact ⟨times.map f,.inr (fun t ht z=>List.mem_map.mpr ⟨t,exactT t ht z,rfl⟩)⟩
theorem graph_and_surfaces (complete:orderComplete R)(F:I→R→V R)(H:J→V R→R)
 (edges:List I)(surfaces:List J)(wanted:List (V R))
 (continuous:∀i∈edges,pathContinuous (F i))(embedded:∀i∈edges,embedding (F i))
 (contacts:∀i∈edges,∀j∈edges,localAlternative (F i) (F j))
 (tests:∀i∈edges,∀s∈surfaces,levelTest (fun t=>H s (F i t)))
 (levelCts:∀i∈edges,∀s∈surfaces,∀x,continuouslyAt (fun t=>H s (F i t)) x):
 ∃m:List (V R),(∀p∈wanted,p∈m) ∧ (∀i∈edges,Nonempty (Tree (F i) m 0 1)) ∧
 (∀i∈edges,∀j∈edges,∀a:Atom (F i) m,∀b:Atom (F j) m,sameCarrier a b ∨ jointEnds a b) ∧
 (∀i∈edges,∀s∈surfaces,∀a:Atom (F i) m,surfaceAdapted (F i) (H s) a):=by
 classical
 let S:=fun i j=>if hi:i∈edges then if hj:j∈surfaces then Classical.choose (surface_pins complete (F i) (H j) (tests i hi j hj)) else [] else []
 have spec (i:I)(hi:i∈edges)(j:J)(hj:j∈surfaces):
    (∀t,segment t→H j (F i t)=0) ∨ ∀t,segment t→H j (F i t)=0→F i t∈S i j:=by
   dsimp [S];rw [dif_pos hi,dif_pos hj];exact Classical.choose_spec (surface_pins complete (F i) (H j) (tests i hi j hj))
 let extra:=edges.flatMap (fun i=>surfaces.flatMap (fun j=>S i j))
 obtain ⟨m,includes,trees,crossings⟩:=finite_family complete F edges (wanted++extra) continuous embedded contacts
 refine ⟨m,fun p hp=>includes p (List.mem_append.mpr (.inl hp)),trees,crossings,?_⟩
 intro i hi s hs a;rcases spec i hi s hs with whole|points
 · exact .inl (fun t ht=>whole t (on_segment a ht))
 · right;apply signed_atom complete (fun t=>H s (F i t)) (levelCts i hi s hs) a.lo a.hi a.direction
   intro t inside zero;apply a.free t inside;apply includes;apply List.mem_append.mpr;right
   exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨s,hs,points t (on_segment a (closed_of_open inside)) zero⟩⟩
#print axioms graph_and_surfaces
end LQG.Kinematics.AnalyticMesh
