import LQG.Kinematics.AnalyticMeshManifoldTotalWeyl
import LQG.Kinematics.AnalyticMeshFluxSelectedVacuum
/-! Replacing just one genuine manifold link in an arbitrary joint
gravity/matter law: no product assumption and no invariance hypothesis
phrased directly for the *coarse* fictitious translation. We average
the output insertion of the bona-fide global fine Weyl step. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P V Ω B:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
def PuncturedGraph.read (G:PuncturedGraph a t)(W:Oriented P R)(c:Cell D):Spin R:=
 W.transport (c.tree G.contains)
def PuncturedGraph.rest (G:PuncturedGraph a t)(W:Oriented P R)(cs:List (Cell D)):List (Spin R):=cs.map (G.read W)
theorem PuncturedGraph.raw (G:PuncturedGraph a t)(W:Oriented P R):
 G.read W a=W.transport G.left*W.transport G.right:=
 (W.tree_independent _ (.join G.left G.right)).trans (W.join G.left G.right)
structure Smearings (d:Disk a t) where
 allowed:(P→Spin R)→Prop
 amplitude:∀k:Spin R,0≤k.val.s→∃K,allowed K ∧ K (a.edge.path t)=k
theorem local_haar_replacement (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(allowed:Smearings d)(M:TestHaar R V)(E:(Ω→V)→V)
 (A:Ω→Oriented P R)(matter:Ω→B)(cs:List (Cell D))(clear:∀b∈cs,b∈basisOf D ∧ b.key≠a.key)
 (F:Spin R→List (Spin R)→B→V)
 (test:∀z,M.admissible (fun q=>F q (G.rest (A z) cs) (matter z)))
 (invariant:∀K,allowed.allowed K→
  E (fun z=>let A':=d.acted K G.fine (A z);F (G.read A' a) (G.rest A' cs) (matter z))=
  E (fun z=>F (G.read (A z) a) (G.rest (A z) cs) (matter z)))
 (swap:M.I (fun q=>E (fun z=>F ((A z).transport G.left*q*(A z).transport G.right) (G.rest (A z) cs) (matter z)))=
  E (fun z=>M.I (fun q=>F ((A z).transport G.left*q*(A z).transport G.right) (G.rest (A z) cs) (matter z)))):
 E (fun z=>F (G.read (A z) a) (G.rest (A z) cs) (matter z))=
 E (fun z=>M.I (fun q=>F q (G.rest (A z) cs) (matter z))):=by
 let F':=fun (q:Spin R)(o:List (Spin R)×B)=>F q o.1 o.2
 let other:=fun z=>(G.rest (A z) cs,matter z)
 have base:(fun z=>F (G.read (A z) a) (G.rest (A z) cs) (matter z))=(fun z=>F' ((A z).transport G.left*(A z).transport G.right) (other z)):=by
   funext z;rw [G.raw]
 rw [base]
 apply private_conditional M E (fun z=>(A z).transport G.left) (fun z=>(A z).transport G.right) other F' test _ swap
 intro q
 obtain ⟨k,sq,pos⟩:=spin_half complete q
 obtain ⟨K,good,hit⟩:=allowed.amplitude k pos
 have matchF (z:Ω):
   let Z:=d.acted K G.fine (A z)
   F (G.read Z a) (G.rest Z cs) (matter z)=F' ((A z).transport G.left*q*(A z).transport G.right) (other z):=by
   let Z:=d.acted K G.fine (A z)
   obtain ⟨active,rest⟩:=d.global_step complete ops G inside K (A z)
   have r:G.read Z a=(A z).transport G.left*q*(A z).transport G.right:=
     (Z.tree_independent _ (.join G.left G.right)).trans (by simpa only [hit,sq] using active)
   have quiet:G.rest Z cs=G.rest (A z) cs:=list_equal_on _ _ _ (fun b hb=>rest b (clear b hb).1 (clear b hb).2)
   change F (G.read Z a) (G.rest Z cs) _=_
   rw [r,quiet]
 exact (congrArg E (funext matchF)).symm.trans ((invariant K good).trans (congrArg E base))
#print axioms local_haar_replacement
end LQG.Kinematics.AnalyticMesh.AtlasGeom

