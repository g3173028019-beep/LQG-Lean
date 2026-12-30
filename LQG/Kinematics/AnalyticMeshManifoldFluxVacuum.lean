import LQG.Kinematics.AnalyticMeshManifoldConditionalHaar
import LQG.Kinematics.AnalyticMeshManifoldColorDetector
/-! The AL product law including spectators, from physical private flux
invariance on actual manifold refinements. The punctures and finer graphs
are constructed, not posited as mutually independent probability charts. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P V Ω B:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}
structure CoherentSamples (D:Graph es)(Ω:Type) where
 observation:Ω→Cell D→Spin R
 fine:Graph es→Ω→Oriented P R
 natural:∀F:Graph es,∀inc:∀x∈D.marks,x∈F.marks,∀z c,(fine F z).transport (c.tree inc)=observation z c
def CoherentSamples.word (X:CoherentSamples D Ω)(cs:List (Cell D))(z:Ω):List (Spin R):=cs.map (X.observation z)
structure Laboratory (c:Cell D) where
 t:R
 internal:openRange c.atom.lo c.atom.hi t
 disk:Disk c t
 graph:PuncturedGraph c t
 allowed:Smearings disk
def laboratories (complete:orderComplete R)(ops:HoodOps S)(compat:coordinated es)
 (regular:∀c:Cell D,Immersed c)(smear:∀(a:Cell D) t,∀d:Disk a t,Smearings d)(c:Cell D):Laboratory c:=
 let h:=midpoint_inside _ _ c.atom.direction
 let t:=Classical.choose h;let it:=Classical.choose_spec h
 let cap:=regular c t it;let C:=Classical.choose cap
 let born:=local_private_surface complete ops c t it C (Classical.choose_spec cap)
 let d:=Classical.choose born
 ⟨t,it,d,Classical.choice (finite_punctured_graph complete compat it),smear c t d⟩
variable (X:CoherentSamples D Ω)(M:TestHaar R V)(E:(Ω→V)→V)(matter:Ω→B)
structure JointTest (c:Cell D)(cs:List (Cell D))(L:Laboratory c)(F:List (Spin R)→B→V):Prop where
 slice:∀z,M.admissible (fun q=>F (q::L.graph.rest (X.fine L.graph.fine z) cs) (matter z))
 invariant:∀K,L.allowed.allowed K→
   E (fun z=>let A':=L.disk.acted K L.graph.fine (X.fine L.graph.fine z);F (L.graph.read A' c::L.graph.rest A' cs) (matter z))=
   E (fun z=>F (L.graph.read (X.fine L.graph.fine z) c::L.graph.rest (X.fine L.graph.fine z) cs) (matter z))
 fubini:M.I (fun q=>E (fun z=>let A:=X.fine L.graph.fine z;F ((A.transport L.graph.left*q*A.transport L.graph.right)::L.graph.rest A cs) (matter z)))=
   E (fun z=>let A:=X.fine L.graph.fine z;M.I (fun q=>F ((A.transport L.graph.left*q*A.transport L.graph.right)::L.graph.rest A cs) (matter z)))
def CompatibleTests (lab:(c:Cell D)→Laboratory c):(cs:List (Cell D))→(List (Spin R)→B→V)→Prop
 | [],_=>True
 | c::cs,F=>JointTest X M E matter c cs (lab c) F ∧ CompatibleTests lab cs (averageHead M F)
theorem unique_joint (complete:orderComplete R)(ops:HoodOps S)(lab:(c:Cell D)→Laboratory c)(cs:List (Cell D))
 (active:∀c∈cs,c∈basisOf D)(independent:(cs.map Cell.key).Nodup)(F:List (Spin R)→B→V)
 (legit:CompatibleTests X M E matter lab cs F):
 E (fun z=>F (X.word cs z) (matter z))=E (fun z=>productAverage M cs.length F (matter z)):=by
 induction cs generalizing F with
 | nil=>rfl
 | cons c cs ih=>
  let L:=lab c
  obtain ⟨step,remaining⟩:=legit;obtain ⟨outside,nd⟩:=List.nodup_cons.mp independent
  have inRest:∀j∈cs,j∈basisOf D:=fun j h=>active j (List.mem_cons_of_mem _ h)
  have clear (j:Cell D)(h:j∈cs):j∈basisOf D ∧ j.key≠c.key:=⟨inRest j h,fun e=>outside (List.mem_map.mpr ⟨j,h,e⟩)⟩
  have one:=local_haar_replacement complete ops L.disk L.graph L.internal L.allowed M E (X.fine L.graph.fine) matter cs clear
    (fun q qs b=>F (q::qs) b) step.slice step.invariant step.fubini
  have rest (z:Ω):L.graph.rest (X.fine L.graph.fine z) cs=X.word cs z:=
   list_equal_on _ _ _ (fun j _=>X.natural L.graph.fine L.graph.contains z j)
  have read (z:Ω):L.graph.read (X.fine L.graph.fine z) c=X.observation z c:=X.natural _ _ _ _
  have before:(fun z=>F (X.word (c::cs) z) (matter z))=(fun z=>F (L.graph.read (X.fine L.graph.fine z) c::L.graph.rest (X.fine L.graph.fine z) cs) (matter z)):=by
    funext z;rw [rest,read];rfl
  have after:(fun z=>M.I (fun q=>F (q::L.graph.rest (X.fine L.graph.fine z) cs) (matter z)))=(fun z=>averageHead M F (X.word cs z) (matter z)):=by
    funext z;rw [rest];rfl
  exact (congrArg E before).trans (one.trans ((congrArg E after).trans (ih inRest nd _ remaining)))
#print axioms laboratories
#print axioms unique_joint
end LQG.Kinematics.AnalyticMesh.AtlasGeom

