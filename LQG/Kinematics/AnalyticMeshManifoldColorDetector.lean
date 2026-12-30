import LQG.Kinematics.AnalyticMeshManifoldPrivateCasimir
/-! A reduced nonvacuum spin-network has a detectable positive eigenmode
on an actual, arbitrarily small, private surface in an arbitrary chart.
No countability assumption on the set of embedded graphs or surfaces. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
def Disk.surface (d:Disk a t):P→Prop:=fun x=>d.region x ∧ d.level x=0
def Disk.shrink (ops:HoodOps S)(d:Disk a t)(W:P→Prop)(around:S.hood (a.edge.path t) W):Disk a t where
 C:=d.C
 axis:=d.axis
 up:=d.up
 region x:=d.region x ∧ W x
 around:=ops.meet _ _ _ d.around around
 actual x h:=d.actual x h.1
 oneSided v b r:=d.oneSided v b r.1
 others b pres ne v hv h:=d.others b pres ne v hv h.1
def Immersed (a:Cell D):Prop:=∀v,openRange a.atom.lo a.atom.hi v→
 ∃C:LocalMap S (a.edge.path v) (V R),regularPathAt (C.coord∘a.edge.path) v
structure ColoredGraph (S:Space P)(R:Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] where
 edges:List (Edge S R)
 graph:Graph edges
 color:(P→Prop)→Nat
 active:Cell graph
 nontrivial:color active.key≠0
 immersed:Immersed active
theorem ColoredGraph.detector (complete:orderComplete R)(ops:HoodOps S)(g:ColoredGraph S R):
 ∃v:R,openRange g.active.atom.lo g.active.atom.hi v ∧
 ∀W:P→Prop,S.hood (g.active.edge.path v) W→
 ∃d:Disk g.active v,(∀x,d.surface x→W x) ∧
 ((∀x,g.active.key x ∧ d.surface x ↔ x=g.active.edge.path v) ∧
 (0<(casimirArea complete).a 1 ∧ (casimirArea complete).a 1≤d.punctureArea (casimirArea complete) g.color)):=by
 obtain ⟨v,inside⟩:=midpoint_inside _ _ g.active.atom.direction
 obtain ⟨C,imm⟩:=g.immersed v inside
 obtain ⟨d,_⟩:=local_private_surface complete ops g.active v inside C imm
 refine ⟨v,inside,?_⟩;intro W near
 let k:=d.shrink ops W near
 have det:=k.spin_detected complete ops inside g.color g.nontrivial
 exact ⟨k,fun _ h=>h.1.2,fun x=>k.single_point ops inside x,det.1,det.2.1⟩
#print axioms ColoredGraph.detector
end LQG.Kinematics.AnalyticMesh.AtlasGeom

