import LQG.Kinematics.AnalyticMeshManifoldMagneticWords
import LQG.Kinematics.AnalyticMeshManifoldAreaVacuum
/-! A magnetic label is now on an actual independent analytic subarc, not
a supplied coloring of every set of space points. Produce the genuine
local cut for that same graph variable, with its exact spectral weight. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.Magnetic
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}
attribute [local instance] Classical.propDecidable
private theorem list_uniq {A K:Type}(key:A→K)(xs:List A)(good:(xs.map key).Nodup){u v:A}
 (a:u∈xs)(b:v∈xs)(eq:key u=key v):u=v:=by
 induction xs with
 | nil=>simp at a
 | cons z xs ih=>
   obtain ⟨first,rest⟩:=List.nodup_cons.mp good
   rcases List.mem_cons.mp a with u0|ua <;> rcases List.mem_cons.mp b with v0|va
   · exact u0.trans v0.symm
   · exact False.elim (first (List.mem_map.mpr ⟨v,va,eq.symm.trans (congrArg _ u0)⟩))
   · exact False.elim (first (List.mem_map.mpr ⟨u,ua,eq.trans (congrArg _ v0)⟩))
   · exact ih rest ua va
theorem slot_eq {a b:Slot D}(h:a.val.key=b.val.key):a=b:=Subtype.ext (list_uniq Cell.key _ (distinguished D) a.property b.property h)
def spinColor (j:Slot D→Nat)(k:P→Prop):Nat:=if yes:used D k then j (ofKey D k yes) else 0
theorem spin_at (j:Slot D→Nat)(a:Slot D):spinColor j a.val.key=j a:=by
 let ok:used D a.val.key:=⟨a.val,a.property,rfl⟩
 rw [spinColor,dite_eq_left ok]
 exact congrArg j (slot_eq ((Classical.choose_spec ok).2))
theorem actual_cut (ops:HoodOps S)(complete:orderComplete R)(Patches:Patches S R)(j:Slot D→Nat)(a:Slot D)(nz:j a≠0)
 (available:∀t,openRange a.val.atom.lo a.val.atom.hi t→∃C:LocalMap S (a.val.edge.path t) (Polymer.Tetra.V R),
  Patches.chart C ∧ regularPathAt (C.coord∘a.val.edge.path) t):
 ∃t:R,∃d:Disk a.val t,openRange a.val.atom.lo a.val.atom.hi t ∧ Patches.admits d.surface ∧
 (∀i:Slot D,d.hits i.val↔i=a) ∧ d.punctureArea (casimirArea complete) (spinColor j)=(casimirArea complete).a (j a) ∧
 0<d.punctureArea (casimirArea complete) (spinColor j):=by
 obtain ⟨t,inner⟩:=midpoint_inside a.val.atom.lo a.val.atom.hi a.val.atom.direction
 obtain ⟨C,ok,reg⟩:=available t inner
 obtain ⟨d,eq⟩:=local_private_surface complete ops a.val t inner C reg
 obtain ⟨d',_,_,admit⟩:=Patches.localCut d (eq ▸ ok)
 have eigen: d'.punctureArea (casimirArea complete) (spinColor j)=(casimirArea complete).a (j a):=by rw [d'.eigenvalue ops inner,spin_at]
 refine ⟨t,d',inner,admit,?_,eigen,?_⟩
 · intro b;rw [d'.physical_hit ops inner b.val b.property];exact ⟨slot_eq,fun e=>congrArg (fun q:Slot D=>q.val.key) e⟩
 · have h:=d'.spin_detected complete ops inner (spinColor j) (by simpa only [spin_at] using nz)
   have p:=h.1;have q:=h.2.1;grind
#print axioms slot_eq
#print axioms actual_cut
end LQG.Kinematics.AnalyticMesh.AtlasGeom.Magnetic
