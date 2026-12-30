import LQG.Kinematics.AnalyticMeshManifoldPrivateSurgery
/-! A finite common graph crossing the actual private manifold surface.
Unlike a level function in global Euclidean coordinates, the graph
needs no global analytic extension of the little disk. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
structure PuncturedGraph (a:Cell D)(t:R) where
 fine:Graph es
 contains:∀p∈D.marks,p∈fine.marks
 left:Tree a.edge.path fine.marks a.atom.lo t
 right:Tree a.edge.path fine.marks t a.atom.hi
theorem finite_punctured_graph (complete:orderComplete R)(compat:coordinated es)
 (inside:openRange a.atom.lo a.atom.hi t):Nonempty (PuncturedGraph a t):=by
 obtain ⟨F,pins⟩:=joint_graph complete es compat (a.edge.path t::D.marks)
 have inc:∀p∈D.marks,p∈F.marks:=fun p hp=>pins p (List.mem_cons_of_mem _ hp)
 have center:a.edge.path t∈F.marks:=pins _ (List.mem_cons_self ..)
 obtain ⟨t0,t1⟩:=on_segment a.atom (closed_of_open inside)
 refine ⟨⟨F,inc,Classical.choice (interval_cut a.edge.path a.edge.embedded _ a.atom.begin0 t1 inside.1 (inc _ a.atom.left) center),
  Classical.choice (interval_cut a.edge.path a.edge.embedded _ t0 a.atom.end1 inside.2 center (inc _ a.atom.right))⟩⟩
theorem physical_private_pulse (complete:orderComplete R)(ops:HoodOps S)(compat:coordinated es)
 (inside:openRange a.atom.lo a.atom.hi t)(d:Disk a t)(q:Spin R):
 ∃G:PuncturedGraph a t,∃k:Spin R,k*k=q ∧
 ∀K:P→Spin R,K (a.edge.path t)=k→
 (∀V:Atom a.edge.path G.fine.marks→Spin R,
 evalTree (d.rot K V) (.join G.left G.right)=evalTree V G.left*q*evalTree V G.right) ∧
 (∀c∈basisOf D,c.key≠a.key→∀V:Atom c.edge.path G.fine.marks→Spin R,
 evalTree (d.rot K V) (c.tree G.contains)=evalTree V (c.tree G.contains)):=by
 obtain ⟨G⟩:=finite_punctured_graph complete compat inside
 obtain ⟨k,root,_⟩:=spin_half complete q
 refine ⟨G,k,root,?_⟩;intro K val
 constructor
 · intro V;rw [d.actual_pulse ops K V inside G.left G.right,val,root]
 · intro c pres ne V;exact d.spectator K c pres ne V (c.tree G.contains)
#print axioms physical_private_pulse
end LQG.Kinematics.AnalyticMesh.AtlasGeom

