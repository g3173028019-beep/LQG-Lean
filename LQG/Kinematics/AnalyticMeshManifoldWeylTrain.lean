import LQG.Kinematics.AnalyticMeshPunctureFourTurns
import LQG.Kinematics.AnalyticMeshManifoldConditionalHaar
/-! Temporal composition of real private-surface flux pulses, including
fine subtransport, reversed order on the outgoing half, and untouched
spectator Wilson links. Independent half control comes from the Lie
group, not from granting arbitrary per-end frame transformations. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
theorem Disk.halves (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(K:P→Spin R)(W:Oriented P R):
 let Z:=d.acted K G.fine W
 Z.transport G.left=W.transport G.left*K (a.edge.path t) ∧
 Z.transport G.right=K (a.edge.path t)*W.transport G.right:=by
 have lo:=inside.1;have hi:=inside.2
 have neg (e:Atom a.edge.path G.fine.marks)(he:e∈leaves G.left)(b:Bool)(atT:endTime e b=t):germSide e b d.level=.below:=by
   obtain ⟨x,y⟩:=bounds_tree G.left e he;have dir:=e.direction;cases b
   · exact (d.germ_incident e ⟨x,by grind⟩).1 atT
   · change e.lo=t at atT;exact False.elim (by grind)
 have pos (e:Atom a.edge.path G.fine.marks)(he:e∈leaves G.right)(b:Bool)(atT:endTime e b=t):germSide e b d.level=.above:=by
   obtain ⟨x,y⟩:=bounds_tree G.right e he;have dir:=e.direction;cases b
   · change e.hi=t at atT;exact False.elim (by grind)
   · exact (d.germ_incident e ⟨by grind,y⟩).2 atT
 constructor
 · rw [d.acted_tree complete K W _ a.present,d.acted_half ops K _ G.left ⟨by grind,by grind⟩ .below neg]
   simp only [timeMask,atGerm,if_neg (show a.atom.lo≠t by grind),if_true,unitL,inv_inv];rfl
 · rw [d.acted_tree complete K W _ a.present,d.acted_half ops K _ G.right ⟨by grind,by grind⟩ .above pos]
   simp only [timeMask,atGerm,if_neg (show a.atom.hi≠t by grind),if_true,inv_unit,unitR];rfl
def Disk.train (d:Disk a t)(G:PuncturedGraph a t):List (P→Spin R)→Oriented P R→Oriented P R
 | [],W=>W
 | f::fs,W=>d.train G fs (d.acted f G.fine W)
def amplitudes (p:P)(fs:List (P→Spin R)):=fs.map (fun f=>f p)
theorem Disk.half_train (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(fs:List (P→Spin R))(W:Oriented P R):
 let Z:=d.train G fs W;let p:=amplitudes (a.edge.path t) fs
 Z.transport G.left=W.transport G.left*incoming p ∧ Z.transport G.right=outgoing p*W.transport G.right ∧
 ∀c∈basisOf D,c.key≠a.key→G.read Z c=G.read W c:=by
 induction fs generalizing W with
 | nil=>simp [train,amplitudes,incoming,outgoing,unitR,unitL]
 | cons k ks ih=>
   let head:=d.acted k G.fine W
   obtain ⟨l,r,quiet⟩:=ih head
   obtain ⟨plus,minus⟩:=d.halves complete ops G inside k W
   obtain ⟨_,sp⟩:=d.global_step complete ops G inside k W
   dsimp only [train,amplitudes,List.map_cons,incoming,outgoing]
   constructor
   · change (d.train G ks head).transport G.left=_;rw [l,show head.transport G.left=_ from plus,assoc];rfl
   constructor
   · change (d.train G ks head).transport G.right=_;rw [r,show head.transport G.right=_ from minus];exact (assoc _ _ _).symm
   · intro c mem ne;exact (quiet c mem ne).trans (sp c mem ne)
#print axioms Disk.halves
#print axioms Disk.half_train
end LQG.Kinematics.AnalyticMesh.AtlasGeom

